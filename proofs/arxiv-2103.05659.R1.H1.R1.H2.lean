import OMAReductions.R_arxiv_2103_05659_R1_H1_R1
import Mathlib

namespace OMA.P_arxiv_2103_05659_R1_H1_R1_H2

open Manifold Bundle MeasureTheory Set OMA.S_arxiv_2103_05659
open scoped Manifold ContDiff BigOperators Matrix Topology

noncomputable section

section LinearAlgebra

/-- Positive definite `4 × 4` real matrix factors as `Mᵀ * M` with `M` invertible. -/
private lemma posDef_exists_factor {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef) :
    ∃ M : Matrix (Fin 4) (Fin 4) ℝ, IsUnit M.det ∧ G = Mᵀ * M := by
  have hH : G.IsHermitian := hG.isHermitian
  let U : Matrix (Fin 4) (Fin 4) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ)
  let ev : Fin 4 → ℝ := hH.eigenvalues
  let d : Fin 4 → ℝ := fun i => Real.sqrt (ev i)
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal d * Uᵀ
  have hU_mul : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hU_det_ne : Uᵀ.det ≠ 0 := by
    intro h0
    have h1 : (U * Uᵀ).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    rw [hU_mul, Matrix.det_one] at h1
    exact one_ne_zero h1
  have hd_pos : ∀ i, 0 < d i := fun i => Real.sqrt_pos.mpr (hG.eigenvalues_pos i)
  have hM_det : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    simp only [M, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (hd_pos i).ne') hU_det_ne
  refine ⟨M, hM_det, ?_⟩
  have hspec : G = U * Matrix.diagonal ev * Uᵀ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  rw [hspec]
  have hdd : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal ev := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (hG.eigenvalues_pos i).le
  simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
  calc U * Matrix.diagonal ev * Uᵀ
      = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by rw [hdd]
    _ = U * Matrix.diagonal d * (Matrix.diagonal d * Uᵀ) := by
        simp only [Matrix.mul_assoc]

/-- Alternating sum over `S₄`. -/
private def permSum4 (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * T (σ 0) (σ 1) (σ 2) (σ 3)

private def vec4 (a b c d : Fin 4) : Fin 4 → Fin 4
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private lemma mul_sum4 (a : ℝ) (f₁ f₂ f₃ f₄ : Fin 4 → ℝ) :
    a * (∑ i : Fin 4, f₁ i) * (∑ j : Fin 4, f₂ j) * (∑ k : Fin 4, f₃ k) * (∑ l : Fin 4, f₄ l) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, a * f₁ i * f₂ j * f₃ k * f₄ l := by
  have h1 : a * (∑ i : Fin 4, f₁ i) = ∑ i : Fin 4, a * f₁ i := Finset.mul_sum ..
  rw [h1]
  have h2 : (∑ i : Fin 4, a * f₁ i) * (∑ j : Fin 4, f₂ j) = ∑ i : Fin 4, ∑ j : Fin 4, a * f₁ i * f₂ j := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
  rw [h2]
  have h3 : (∑ i : Fin 4, ∑ j : Fin 4, a * f₁ i * f₂ j) * (∑ k : Fin 4, f₃ k) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, a * f₁ i * f₂ j * f₃ k := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => Finset.mul_sum ..
  rw [h3]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => Finset.mul_sum ..

private lemma sum_fin4_fun (g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ I : Fin 4 → Fin 4, g (I 0) (I 1) (I 2) (I 3)) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, g a b c d := by
  let e : (Fin 4 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
    { toFun := fun I => (I 0, I 1, I 2, I 3)
      invFun := fun p => vec4 p.1 p.2.1 p.2.2.1 p.2.2.2
      left_inv := fun I => by ext k; fin_cases k <;> rfl
      right_inv := fun ⟨a, b, c, d⟩ => rfl }
  exact (Fintype.sum_equiv e (fun I => g (I 0) (I 1) (I 2) (I 3))
    (fun p => g p.1 p.2.1 p.2.2.1 p.2.2.2) (fun _ => rfl)).trans (by simp [Fintype.sum_prod_type])

private lemma permSum4_linear_pullback (A : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        A a (σ 0) * A b (σ 1) * A c (σ 2) * A d (σ 3) * T a b c d)
      = A.det * permSum4 T := by
  have hLHS :
      (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          A a (σ 0) * A b (σ 1) * A c (σ 2) * A d (σ 3) * T a b c d)
      = ∑ I : Fin 4 → Fin 4,
          (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
            ∏ k : Fin 4, A (I k) (σ k)) * T (I 0) (I 1) (I 2) (I 3) := by
    trans (∑ σ : Equiv.Perm (Fin 4), ∑ I : Fin 4 → Fin 4,
      (Equiv.Perm.sign σ : ℝ) * (∏ k : Fin 4, A (I k) (σ k)) * T (I 0) (I 1) (I 2) (I 3))
    · refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Fin.prod_univ_four]
      rw [sum_fin4_fun (fun a b c d => (Equiv.Perm.sign σ : ℝ) *
        (A a (σ 0) * A b (σ 1) * A c (σ 2) * A d (σ 3)) * T a b c d)]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => by rw [Finset.sum_mul]
  rw [hLHS]
  have hdet_row : ∀ I : Fin 4 → Fin 4,
      (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin 4, A (I k) (σ k)) =
        (Matrix.of fun k j => A (I k) j).det := by
    intro I
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul]
  simp_rw [hdet_row]
  have hzero : ∀ I : Fin 4 → Fin 4, ¬ Function.Bijective I →
      (Matrix.of fun k j => A (I k) j).det = 0 := by
    intro I hnb
    have hni : ¬ Function.Injective I := fun hi => hnb (Finite.injective_iff_bijective.mp hi)
    rw [Function.Injective] at hni
    push Not at hni
    rcases hni with ⟨k₁, k₂, heq, hne⟩
    exact Matrix.det_zero_of_row_eq hne (by ext j; simp [heq])
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun I : Fin 4 → Fin 4 => Function.Bijective I)]
  have hrest : ∑ I ∈ Finset.univ.filter (fun I : Fin 4 → Fin 4 => ¬ Function.Bijective I),
      (Matrix.of fun k j => A (I k) j).det * T (I 0) (I 1) (I 2) (I 3) = 0 := by
    refine Finset.sum_eq_zero fun I hI => ?_
    rw [Finset.mem_filter] at hI
    rw [hzero I hI.2, zero_mul]
  rw [hrest, add_zero, permSum4, Finset.mul_sum]
  refine (Finset.sum_nbij (fun τ : Equiv.Perm (Fin 4) => (τ : Fin 4 → Fin 4)) ?_ ?_ ?_ ?_).symm
  · intro τ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.bijective⟩
  · intro τ₁ _ τ₂ _ h
    exact DFunLike.coe_injective h
  · intro I hI
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hI
    exact ⟨Equiv.ofBijective I hI, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro τ _
    have hsub : (Matrix.of fun k j => A (τ k) j) = A.submatrix τ id := rfl
    rw [hsub, Matrix.det_permute]
    ring

/-- The 4D Schouten identity: antisymmetrizing 5 indices in dimension 4 vanishes. -/
private lemma permSum4_schouten (M : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
      ((∑ q : Fin 4, M (σ 0) q * T q (σ 1) (σ 2) (σ 3)) +
       (∑ q : Fin 4, M (σ 1) q * T (σ 0) q (σ 2) (σ 3)) +
       (∑ q : Fin 4, M (σ 2) q * T (σ 0) (σ 1) q (σ 3)) +
       (∑ q : Fin 4, M (σ 3) q * T (σ 0) (σ 1) (σ 2) q)))
      = M.trace * permSum4 T := by
  let slot (k j : Fin 4) (σ : Equiv.Perm (Fin 4)) : ℝ :=
    (Equiv.Perm.sign σ : ℝ) * M (σ k) (σ j) *
      T (if k = 0 then σ j else σ 0)
        (if k = 1 then σ j else σ 1)
        (if k = 2 then σ j else σ 2)
        (if k = 3 then σ j else σ 3)
  have hrew :
      (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
        ((∑ q : Fin 4, M (σ 0) q * T q (σ 1) (σ 2) (σ 3)) +
         (∑ q : Fin 4, M (σ 1) q * T (σ 0) q (σ 2) (σ 3)) +
         (∑ q : Fin 4, M (σ 2) q * T (σ 0) (σ 1) q (σ 3)) +
         (∑ q : Fin 4, M (σ 3) q * T (σ 0) (σ 1) (σ 2) q)))
      = ∑ k : Fin 4, ∑ j : Fin 4, ∑ σ : Equiv.Perm (Fin 4), slot k j σ := by
    rw [Fin.sum_univ_four]
    have hsw : ∀ k : Fin 4, ∑ j : Fin 4, ∑ σ : Equiv.Perm (Fin 4), slot k j σ =
        ∑ σ : Equiv.Perm (Fin 4), ∑ j : Fin 4, slot k j σ := fun _ => Finset.sum_comm
    simp_rw [hsw]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hq : ∀ (f : Fin 4 → ℝ), ∑ q : Fin 4, f q = ∑ j : Fin 4, f (σ j) := fun f =>
      (Fintype.sum_equiv σ (fun j => f (σ j)) f (fun _ => rfl)).symm
    rw [hq (fun q => M (σ 0) q * T q (σ 1) (σ 2) (σ 3)),
        hq (fun q => M (σ 1) q * T (σ 0) q (σ 2) (σ 3)),
        hq (fun q => M (σ 2) q * T (σ 0) (σ 1) q (σ 3)),
        hq (fun q => M (σ 3) q * T (σ 0) (σ 1) (σ 2) q)]
    simp only [slot, mul_add, Finset.mul_sum, mul_assoc, Fin.reduceEq, ↓reduceIte]
  rw [hrew]
  have hdiag : ∑ k : Fin 4, ∑ σ : Equiv.Perm (Fin 4), slot k k σ = M.trace * permSum4 T := by
    rw [Finset.sum_comm, permSum4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have htr : ∑ k : Fin 4, M (σ k) (σ k) = M.trace := by
      simpa [Matrix.trace] using
        Fintype.sum_equiv σ (fun k => M (σ k) (σ k)) (fun i => M i i) (fun _ => rfl)
    calc ∑ k : Fin 4, slot k k σ
        = ∑ k : Fin 4, (Equiv.Perm.sign σ : ℝ) * M (σ k) (σ k) * T (σ 0) (σ 1) (σ 2) (σ 3) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [slot]
          fin_cases k <;> simp
      _ = (∑ k : Fin 4, M (σ k) (σ k)) * ((Equiv.Perm.sign σ : ℝ) * T (σ 0) (σ 1) (σ 2) (σ 3)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = M.trace * ((Equiv.Perm.sign σ : ℝ) * T (σ 0) (σ 1) (σ 2) (σ 3)) := by rw [htr]
  have hoff : ∀ k j : Fin 4, k ≠ j →
      (∑ σ : Equiv.Perm (Fin 4), slot k j σ) + (∑ σ : Equiv.Perm (Fin 4), slot j k σ) = 0 := by
    intro k j hkj
    have hbij : ∑ σ : Equiv.Perm (Fin 4), slot j k σ =
        ∑ σ : Equiv.Perm (Fin 4), slot j k (σ * Equiv.swap k j) :=
      (Fintype.sum_equiv (Equiv.mulRight (Equiv.swap k j)) _ _ (fun _ => rfl)).symm
    rw [hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hsign : (Equiv.Perm.sign (σ * Equiv.swap k j) : ℝ) = -(Equiv.Perm.sign σ : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap hkj]
      simp
    have hswap_j : (σ * Equiv.swap k j) j = σ k := by simp [Equiv.Perm.mul_apply]
    have hswap_k : (σ * Equiv.swap k j) k = σ j := by simp [Equiv.Perm.mul_apply]
    have harg : ∀ m : Fin 4,
        (if j = m then (σ * Equiv.swap k j) k else (σ * Equiv.swap k j) m) =
        (if k = m then σ j else σ m) := by
      intro m
      by_cases hjm : j = m
      · subst hjm
        simp [hswap_k, hkj]
      · by_cases hkm : k = m
        · subst hkm
          simp [hjm, hswap_k]
        · simp only [hjm, hkm, ↓reduceIte, Equiv.Perm.mul_apply]
          rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hkm) (Ne.symm hjm)]
    dsimp only [slot]
    rw [hsign, hswap_j, harg 0, harg 1, harg 2, harg 3, hswap_k]
    ring
  have hsum_off : ∑ k : Fin 4, ∑ j ∈ Finset.univ.erase k, ∑ σ : Equiv.Perm (Fin 4), slot k j σ = 0 := by
    let F : Fin 4 → Fin 4 → ℝ := fun k j => ∑ σ : Equiv.Perm (Fin 4), slot k j σ
    have h1 : (∑ k : Fin 4, ∑ j ∈ Finset.univ.erase k, F k j) +
        (∑ k : Fin 4, ∑ j ∈ Finset.univ.erase k, F j k) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj => ?_
      exact hoff k j (Finset.ne_of_mem_erase hj).symm
    have h2 : (∑ k : Fin 4, ∑ j ∈ Finset.univ.erase k, F j k) =
        (∑ k : Fin 4, ∑ j ∈ Finset.univ.erase k, F k j) := by
      have hrw : ∀ (G : Fin 4 → Fin 4 → ℝ),
          ∑ k : Fin 4, ∑ j ∈ Finset.univ.erase k, G k j =
          ∑ k : Fin 4, ∑ j : Fin 4, if j = k then 0 else G k j := by
        intro G
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        congr 1; ext j; simp [Finset.mem_erase]
      rw [hrw F, hrw (fun k j => F j k), Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
        by_cases h : k = j <;> simp [h, eq_comm]
    linarith
  have hsplit : (∑ k : Fin 4, ∑ j : Fin 4, ∑ σ : Equiv.Perm (Fin 4), slot k j σ) =
      (∑ k : Fin 4, ∑ σ : Equiv.Perm (Fin 4), slot k k σ) +
      (∑ k : Fin 4, ∑ j ∈ Finset.univ.erase k, ∑ σ : Equiv.Perm (Fin 4), slot k j σ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rw [hsplit, hdiag, hsum_off, add_zero]

private lemma permSum4_schouten_symm (M : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h1 : ∀ a b c d, T a b c d = -T b a c d)
    (h2 : ∀ a b c d, T a b c d = -T a b d c)
    (h3 : ∀ a b c d, T a b c d = T c d a b) :
    4 * (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
      ∑ q : Fin 4, M (σ 0) q * T q (σ 1) (σ 2) (σ 3))
      = M.trace * permSum4 T := by
  have hbase := permSum4_schouten M T
  have heq1 : (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
      ∑ q : Fin 4, M (σ 1) q * T (σ 0) q (σ 2) (σ 3)) =
      (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
      ∑ q : Fin 4, M (σ 0) q * T q (σ 1) (σ 2) (σ 3)) := by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (0 : Fin 4) 1)) _ _ fun σ => ?_
    change (Equiv.Perm.sign σ : ℝ) * ∑ q, M (σ 1) q * T (σ 0) q (σ 2) (σ 3) =
      (Equiv.Perm.sign (σ * Equiv.swap (0 : Fin 4) 1) : ℝ) *
        ∑ q, M ((σ * Equiv.swap (0 : Fin 4) 1) 0) q *
          T q ((σ * Equiv.swap (0 : Fin 4) 1) 1) ((σ * Equiv.swap (0 : Fin 4) 1) 2) ((σ * Equiv.swap (0 : Fin 4) 1) 3)
    have hs : (Equiv.Perm.sign (σ * Equiv.swap (0 : Fin 4) 1) : ℝ) = -(Equiv.Perm.sign σ : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap (by decide)]; simp
    have h0 : (σ * Equiv.swap (0 : Fin 4) 1) 0 = σ 1 := by simp [Equiv.Perm.mul_apply]
    have h1' : (σ * Equiv.swap (0 : Fin 4) 1) 1 = σ 0 := by simp [Equiv.Perm.mul_apply]
    have h2' : (σ * Equiv.swap (0 : Fin 4) 1) 2 = σ 2 := by
      simp [Equiv.Perm.mul_apply, show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide]
    have h3' : (σ * Equiv.swap (0 : Fin 4) 1) 3 = σ 3 := by
      simp [Equiv.Perm.mul_apply, show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide]
    rw [hs, h0, h1', h2', h3', neg_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [h1 (σ 0) q (σ 2) (σ 3)]; ring
  have heq2 : (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
      ∑ q : Fin 4, M (σ 2) q * T (σ 0) (σ 1) q (σ 3)) =
      (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
      ∑ q : Fin 4, M (σ 0) q * T q (σ 1) (σ 2) (σ 3)) := by
    let p : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3
    refine Fintype.sum_equiv (Equiv.mulRight p) _ _ fun σ => ?_
    change (Equiv.Perm.sign σ : ℝ) * ∑ q, M (σ 2) q * T (σ 0) (σ 1) q (σ 3) =
      (Equiv.Perm.sign (σ * p) : ℝ) *
        ∑ q, M ((σ * p) 0) q * T q ((σ * p) 1) ((σ * p) 2) ((σ * p) 3)
    have hs : (Equiv.Perm.sign (σ * p) : ℝ) = (Equiv.Perm.sign σ : ℝ) := by
      rw [map_mul, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; simp
    have hp0 : (σ * p) 0 = σ 2 := by simp [Equiv.Perm.mul_apply, show p 0 = 2 by decide]
    have hp1 : (σ * p) 1 = σ 3 := by simp [Equiv.Perm.mul_apply, show p 1 = 3 by decide]
    have hp2 : (σ * p) 2 = σ 0 := by simp [Equiv.Perm.mul_apply, show p 2 = 0 by decide]
    have hp3 : (σ * p) 3 = σ 1 := by simp [Equiv.Perm.mul_apply, show p 3 = 1 by decide]
    rw [hs, hp0, hp1, hp2, hp3]
    congr 1; refine Finset.sum_congr rfl fun q _ => by rw [h3 (σ 0) (σ 1) q (σ 3)]
  have heq3 : (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
      ∑ q : Fin 4, M (σ 3) q * T (σ 0) (σ 1) (σ 2) q) =
      (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
      ∑ q : Fin 4, M (σ 0) q * T q (σ 1) (σ 2) (σ 3)) := by
    let p : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2
    refine Fintype.sum_equiv (Equiv.mulRight p) _ _ fun σ => ?_
    change (Equiv.Perm.sign σ : ℝ) * ∑ q, M (σ 3) q * T (σ 0) (σ 1) (σ 2) q =
      (Equiv.Perm.sign (σ * p) : ℝ) *
        ∑ q, M ((σ * p) 0) q * T q ((σ * p) 1) ((σ * p) 2) ((σ * p) 3)
    have hs : (Equiv.Perm.sign (σ * p) : ℝ) = (Equiv.Perm.sign σ : ℝ) := by
      rw [map_mul, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; simp
    have hp0 : (σ * p) 0 = σ 3 := by simp [Equiv.Perm.mul_apply, show p 0 = 3 by decide]
    have hp1 : (σ * p) 1 = σ 2 := by simp [Equiv.Perm.mul_apply, show p 1 = 2 by decide]
    have hp2 : (σ * p) 2 = σ 1 := by simp [Equiv.Perm.mul_apply, show p 2 = 1 by decide]
    have hp3 : (σ * p) 3 = σ 0 := by simp [Equiv.Perm.mul_apply, show p 3 = 0 by decide]
    rw [hs, hp0, hp1, hp2, hp3]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [h3 (σ 0) (σ 1) (σ 2) q, h1 (σ 2) q (σ 0) (σ 1), h2 q (σ 2) (σ 0) (σ 1)]; ring
  have hsplit : (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
      ((∑ q : Fin 4, M (σ 0) q * T q (σ 1) (σ 2) (σ 3)) +
       (∑ q : Fin 4, M (σ 1) q * T (σ 0) q (σ 2) (σ 3)) +
       (∑ q : Fin 4, M (σ 2) q * T (σ 0) (σ 1) q (σ 3)) +
       (∑ q : Fin 4, M (σ 3) q * T (σ 0) (σ 1) (σ 2) q))) =
      (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
        ∑ q : Fin 4, M (σ 0) q * T q (σ 1) (σ 2) (σ 3)) +
      (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
        ∑ q : Fin 4, M (σ 1) q * T (σ 0) q (σ 2) (σ 3)) +
      (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
        ∑ q : Fin 4, M (σ 2) q * T (σ 0) (σ 1) q (σ 3)) +
      (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
        ∑ q : Fin 4, M (σ 3) q * T (σ 0) (σ 1) (σ 2) q) := by
    simp only [mul_add, Finset.sum_add_distrib]
  linarith

private def pfaffianSum (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
    (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
      R (σ 0) (σ 1) (τ 0) (τ 1) * R (σ 2) (σ 3) (τ 2) (τ 3)

private def eps4 (I : Fin 4 → Fin 4) : ℝ :=
  (Matrix.of fun r c : Fin 4 => if I r = c then (1 : ℝ) else 0).det

private lemma eps4_eq_zero_of_not_bijective {I : Fin 4 → Fin 4} (h : ¬ Function.Bijective I) :
    eps4 I = 0 := by
  have hni : ¬ Function.Injective I := fun hi => h (Finite.injective_iff_bijective.mp hi)
  rw [Function.Injective] at hni; push Not at hni
  rcases hni with ⟨k₁, k₂, heq, hne⟩
  exact Matrix.det_zero_of_row_eq hne (by ext c; simp [heq])

private lemma eps4_perm (σ : Equiv.Perm (Fin 4)) : eps4 σ = (Equiv.Perm.sign σ : ℝ) := by
  have h : (Matrix.of fun r c : Fin 4 => if σ r = c then (1 : ℝ) else 0) =
      (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix σ id := by
    ext r c; simp [Matrix.one_apply]
  rw [eps4, h, Matrix.det_permute, Matrix.det_one]
  simp

private lemma eps4_mul_eps4 (I J : Fin 4 → Fin 4) :
    eps4 I * eps4 J =
      ∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign ρ : ℝ) *
        (∏ k : Fin 4, (if I (ρ k) = J k then (1 : ℝ) else 0)) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r c => if I r = c then 1 else 0
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r c => if J r = c then 1 else 0
  have hAB : A * Bᵀ = Matrix.of fun r c => if I r = J c then 1 else 0 := by
    ext r c
    simp only [A, B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (I r)]
    · by_cases h : I r = J c <;> simp [h, eq_comm]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  calc eps4 I * eps4 J = A.det * Bᵀ.det := by rw [eps4, eps4, Matrix.det_transpose]
    _ = (A * Bᵀ).det := (Matrix.det_mul A Bᵀ).symm
    _ = ∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign ρ : ℝ) *
          (∏ k : Fin 4, (if I (ρ k) = J k then (1 : ℝ) else 0)) := by
        rw [hAB, Matrix.det_apply]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        simp [Units.smul_def, zsmul_eq_mul]

/-- Orthonormal-frame Pfaffian = `4 * (|Rm|^2 - 4 |Ric|^2 + s^2)`. -/
private lemma pfaffianSum_orthonormal (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h1 : ∀ i j k l, R i j k l = -R j i k l)
    (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l = R k l i j) :
    pfaffianSum R =
      4 * ((∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, (R i j k l)^2) -
           4 * (∑ j : Fin 4, ∑ k : Fin 4, (∑ a : Fin 4, R a j k a)^2) +
           (∑ j : Fin 4, ∑ a : Fin 4, R a j j a)^2) := by
  have hpf : pfaffianSum R = ∑ I : Fin 4 → Fin 4, ∑ J : Fin 4 → Fin 4,
      eps4 I * eps4 J * R (I 0) (I 1) (J 0) (J 1) * R (I 2) (I 3) (J 2) (J 3) := by
    have hsum_bi : ∀ f : (Fin 4 → Fin 4) → ℝ, (∀ I, ¬ Function.Bijective I → f I = 0) →
        ∑ I : Fin 4 → Fin 4, f I = ∑ σ : Equiv.Perm (Fin 4), f σ := by
      intro f hf
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun I : Fin 4 → Fin 4 => Function.Bijective I)]
      have h0 : ∑ I ∈ Finset.univ.filter (fun I => ¬ Function.Bijective I), f I = 0 :=
        Finset.sum_eq_zero fun I hI => hf I (Finset.mem_filter.mp hI).2
      rw [h0, add_zero]
      exact (Finset.sum_nbij (fun σ : Equiv.Perm (Fin 4) => (σ : Fin 4 → Fin 4))
        (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩)
        (fun _ _ _ _ h => DFunLike.coe_injective h)
        (fun I hI => by
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hI
          exact ⟨Equiv.ofBijective I hI, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
        (fun _ _ => rfl)).symm
    rw [hsum_bi]
    · unfold pfaffianSum
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hsum_bi]
      · refine Finset.sum_congr rfl fun τ _ => by rw [eps4_perm, eps4_perm]
      · intro J hJ; rw [eps4_eq_zero_of_not_bijective hJ]; ring
    · intro I hI
      refine Finset.sum_eq_zero fun J _ => ?_
      rw [eps4_eq_zero_of_not_bijective hI]; ring
  rw [hpf]
  simp_rw [eps4_mul_eps4]
  have hcollapse :
      (∑ I : Fin 4 → Fin 4, ∑ J : Fin 4 → Fin 4,
        (∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign ρ : ℝ) *
          (∏ k : Fin 4, (if I (ρ k) = J k then (1 : ℝ) else 0))) *
          R (I 0) (I 1) (J 0) (J 1) * R (I 2) (I 3) (J 2) (J 3))
      = ∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign ρ : ℝ) *
          ∑ I : Fin 4 → Fin 4,
            R (I 0) (I 1) (I (ρ 0)) (I (ρ 1)) * R (I 2) (I 3) (I (ρ 2)) (I (ρ 3)) := by
    have h1' : ∀ I J : Fin 4 → Fin 4,
        (∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign ρ : ℝ) *
          (∏ k : Fin 4, (if I (ρ k) = J k then (1 : ℝ) else 0))) *
          R (I 0) (I 1) (J 0) (J 1) * R (I 2) (I 3) (J 2) (J 3) =
        ∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign ρ : ℝ) *
          ((∏ k : Fin 4, (if I (ρ k) = J k then (1 : ℝ) else 0)) *
            (R (I 0) (I 1) (J 0) (J 1) * R (I 2) (I 3) (J 2) (J 3))) := by
      intro I J
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ => by ring
    simp_rw [h1']
    rw [Finset.sum_comm]
    have hswap2 : ∀ J : Fin 4 → Fin 4,
        ∑ I : Fin 4 → Fin 4, ∑ ρ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign ρ : ℝ) *
            ((∏ k : Fin 4, (if I (ρ k) = J k then (1 : ℝ) else 0)) *
              (R (I 0) (I 1) (J 0) (J 1) * R (I 2) (I 3) (J 2) (J 3))) =
        ∑ ρ : Equiv.Perm (Fin 4), ∑ I : Fin 4 → Fin 4,
          (Equiv.Perm.sign ρ : ℝ) *
            ((∏ k : Fin 4, (if I (ρ k) = J k then (1 : ℝ) else 0)) *
              (R (I 0) (I 1) (J 0) (J 1) * R (I 2) (I 3) (J 2) (J 3))) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single (fun k => I (ρ k))]
    · simp
    · intro J _ hne
      have hex : ∃ k : Fin 4, I (ρ k) ≠ J k := by
        by_contra hall
        push Not at hall
        exact hne (funext fun k => (hall k).symm)
      rcases hex with ⟨k, hk⟩
      have hp0 : (∏ m : Fin 4, (if I (ρ m) = J m then (1 : ℝ) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
      rw [hp0, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hcollapse]
  let F : Equiv.Perm (Fin 4) → ℝ := fun ρ =>
    (Equiv.Perm.sign ρ : ℝ) *
      ∑ I : Fin 4 → Fin 4, R (I 0) (I 1) (I (ρ 0)) (I (ρ 1)) * R (I 2) (I 3) (I (ρ 2)) (I (ρ 3))
  let S_rm : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, (R i j k l)^2
  let S_ric : ℝ := ∑ j : Fin 4, ∑ k : Fin 4, (∑ a : Fin 4, R a j k a)^2
  let S_sc : ℝ := (∑ j : Fin 4, ∑ a : Fin 4, R a j j a)^2
  have hF_id : F 1 = S_sc := by
    simp only [F, S_sc, map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
    rw [sum_fin4_fun (fun i j k l => R i j i j * R k l k l)]
    have hneg : ∀ i j : Fin 4, R i j i j = -R i j j i := fun i j => h2 i j i j
    simp_rw [hneg]
    calc (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, (-R i j j i) * (-R k l l k))
        = (∑ i : Fin 4, ∑ j : Fin 4, R i j j i) * (∑ k : Fin 4, ∑ l : Fin 4, R k l l k) := by
          simp_rw [neg_mul_neg, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ j : Fin 4, ∑ a : Fin 4, R a j j a)^2 := by
          rw [sq, Finset.sum_comm]
  have hF_rm : F (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) = S_rm := by
    let ρ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3
    have hs : (Equiv.Perm.sign ρ : ℝ) = 1 := by
      rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; simp
    have hp0 : ρ 0 = 2 := by decide
    have hp1 : ρ 1 = 3 := by decide
    have hp2 : ρ 2 = 0 := by decide
    have hp3 : ρ 3 = 1 := by decide
    change (Equiv.Perm.sign ρ : ℝ) * ∑ I : Fin 4 → Fin 4, R (I 0) (I 1) (I (ρ 0)) (I (ρ 1)) * R (I 2) (I 3) (I (ρ 2)) (I (ρ 3)) = S_rm
    rw [hs, one_mul, hp0, hp1, hp2, hp3, sum_fin4_fun (fun i j k l => R i j k l * R k l i j)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [h3 k l i j, sq]
  have hF_ric : F (Equiv.swap (1 : Fin 4) 2) = -S_ric := by
    let ρ : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) 2
    have hs : (Equiv.Perm.sign ρ : ℝ) = -1 := by
      rw [Equiv.Perm.sign_swap (by decide)]; simp
    have hp0 : ρ 0 = 0 := by decide
    have hp1 : ρ 1 = 2 := by decide
    have hp2 : ρ 2 = 1 := by decide
    have hp3 : ρ 3 = 3 := by decide
    change (Equiv.Perm.sign ρ : ℝ) * ∑ I : Fin 4 → Fin 4, R (I 0) (I 1) (I (ρ 0)) (I (ρ 1)) * R (I 2) (I 3) (I (ρ 2)) (I (ρ 3)) = -S_ric
    rw [hs, hp0, hp1, hp2, hp3, sum_fin4_fun (fun i j k l => R i j i k * R k l j l)]
    have hR : ∀ i j k l : Fin 4, R i j i k * R k l j l = R i j k i * R l k j l := by
      intro i j k l
      have ha : R i j i k = -R i j k i := h2 i j i k
      have hb : R k l j l = -R l k j l := h1 k l j l
      rw [ha, hb]; ring
    have hRic_symm : ∀ j k : Fin 4, (∑ l : Fin 4, R l k j l) = (∑ a : Fin 4, R a j k a) := by
      intro j k
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [h3 a k j a, h1 j a a k, h2 a j a k]; ring
    calc (-1 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, R i j i k * R k l j l
        = -(∑ j : Fin 4, ∑ k : Fin 4, (∑ i : Fin 4, R i j k i) * (∑ l : Fin 4, R l k j l)) := by
          have hRsum : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, R i j i k * R k l j l) =
              ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, R i j k i * R l k j l :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hR i j k l
          rw [hRsum]
          rw [neg_one_mul]; congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = -∑ j : Fin 4, ∑ k : Fin 4, (∑ a : Fin 4, R a j k a)^2 := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hRic_symm j k, sq]
  have hF_mul_01 : ∀ ρ : Equiv.Perm (Fin 4), F (ρ * Equiv.swap (0 : Fin 4) 1) = F ρ := by
    intro ρ
    have hs : (Equiv.Perm.sign (ρ * Equiv.swap (0 : Fin 4) 1) : ℝ) = -(Equiv.Perm.sign ρ : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap (show (0 : Fin 4) ≠ 1 by decide)]; simp
    have h0 : (ρ * Equiv.swap (0 : Fin 4) 1) 0 = ρ 1 := by simp [Equiv.Perm.mul_apply]
    have h1' : (ρ * Equiv.swap (0 : Fin 4) 1) 1 = ρ 0 := by simp [Equiv.Perm.mul_apply]
    have h2' : (ρ * Equiv.swap (0 : Fin 4) 1) 2 = ρ 2 := by
      simp [Equiv.Perm.mul_apply, show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide]
    have h3' : (ρ * Equiv.swap (0 : Fin 4) 1) 3 = ρ 3 := by
      simp [Equiv.Perm.mul_apply, show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide]
    dsimp only [F]
    rw [hs, h0, h1', h2', h3', neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [h2 (I 0) (I 1) (I (ρ 1)) (I (ρ 0))]; ring
  have hF_mul_23 : ∀ ρ : Equiv.Perm (Fin 4), F (ρ * Equiv.swap (2 : Fin 4) 3) = F ρ := by
    intro ρ
    have hs : (Equiv.Perm.sign (ρ * Equiv.swap (2 : Fin 4) 3) : ℝ) = -(Equiv.Perm.sign ρ : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide)]; simp
    have h0 : (ρ * Equiv.swap (2 : Fin 4) 3) 0 = ρ 0 := by
      simp [Equiv.Perm.mul_apply, show Equiv.swap (2 : Fin 4) 3 0 = 0 by decide]
    have h1' : (ρ * Equiv.swap (2 : Fin 4) 3) 1 = ρ 1 := by
      simp [Equiv.Perm.mul_apply, show Equiv.swap (2 : Fin 4) 3 1 = 1 by decide]
    have h2' : (ρ * Equiv.swap (2 : Fin 4) 3) 2 = ρ 3 := by simp [Equiv.Perm.mul_apply]
    have h3' : (ρ * Equiv.swap (2 : Fin 4) 3) 3 = ρ 2 := by simp [Equiv.Perm.mul_apply]
    dsimp only [F]
    rw [hs, h0, h1', h2', h3', neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [h2 (I 2) (I 3) (I (ρ 3)) (I (ρ 2))]; ring
  have hF_01_mul : ∀ ρ : Equiv.Perm (Fin 4), F (Equiv.swap (0 : Fin 4) 1 * ρ) = F ρ := by
    intro ρ
    have hs : (Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1 * ρ) : ℝ) = -(Equiv.Perm.sign ρ : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap (show (0 : Fin 4) ≠ 1 by decide)]; simp
    dsimp only [F]
    rw [hs, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    let sw : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1
    let eI : (Fin 4 → Fin 4) ≃ (Fin 4 → Fin 4) :=
      { toFun := fun I => I ∘ sw
        invFun := fun I => I ∘ sw
        left_inv := fun I => by ext k; simp [sw]
        right_inv := fun I => by ext k; simp [sw] }
    rw [← Fintype.sum_equiv eI _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hsw2 : sw 2 = 2 := by decide
    have hsw3 : sw 3 = 3 := by decide
    simp only [eI, Equiv.coe_fn_mk, Function.comp_apply, Equiv.Perm.mul_apply, sw,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_self, hsw2, hsw3]
    rw [h1 (I 1) (I 0) (I (ρ 0)) (I (ρ 1))]; ring
  have hF_23_mul : ∀ ρ : Equiv.Perm (Fin 4), F (Equiv.swap (2 : Fin 4) 3 * ρ) = F ρ := by
    intro ρ
    have hs : (Equiv.Perm.sign (Equiv.swap (2 : Fin 4) 3 * ρ) : ℝ) = -(Equiv.Perm.sign ρ : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide)]; simp
    dsimp only [F]
    rw [hs, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    let sw : Equiv.Perm (Fin 4) := Equiv.swap (2 : Fin 4) 3
    let eI : (Fin 4 → Fin 4) ≃ (Fin 4 → Fin 4) :=
      { toFun := fun I => I ∘ sw
        invFun := fun I => I ∘ sw
        left_inv := fun I => by ext k; simp [sw]
        right_inv := fun I => by ext k; simp [sw] }
    rw [← Fintype.sum_equiv eI _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hsw0 : sw 0 = 0 := by decide
    have hsw1 : sw 1 = 1 := by decide
    simp only [eI, Equiv.coe_fn_mk, Function.comp_apply, Equiv.Perm.mul_apply, sw,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_self, hsw0, hsw1]
    rw [h1 (I 3) (I 2) (I (ρ 2)) (I (ρ 3))]; ring
  let val (ρ : Equiv.Perm (Fin 4)) : ℝ :=
    if (ρ 0 = 0 ∨ ρ 0 = 1) ∧ (ρ 1 = 0 ∨ ρ 1 = 1) then S_sc
    else if (ρ 0 = 2 ∨ ρ 0 = 3) ∧ (ρ 1 = 2 ∨ ρ 1 = 3) then S_rm
    else -S_ric
  have hF_eq : ∀ ρ : Equiv.Perm (Fin 4), F ρ = val ρ := by
    intro ρ
    have hcase : ∀ a b c d : Bool,
        let L : Equiv.Perm (Fin 4) :=
          (if a then Equiv.swap 0 1 else 1) * (if b then Equiv.swap 2 3 else 1)
        let K : Equiv.Perm (Fin 4) :=
          (if c then Equiv.swap 0 1 else 1) * (if d then Equiv.swap 2 3 else 1)
        ∀ σ, F (L * σ * K) = F σ := by
      intro a b c d L K σ
      dsimp only [L, K]
      have hR : ∀ σ, F (σ * K) = F σ := fun σ => by
        dsimp only [K]; cases c <;> cases d <;> simp [← mul_assoc, hF_mul_01, hF_mul_23]
      have hL : ∀ σ, F (L * σ) = F σ := fun σ => by
        dsimp only [L]; cases a <;> cases b <;> simp [mul_assoc, hF_01_mul, hF_23_mul]
      rw [hR, hL]
    have horbit : ∀ ρ : Equiv.Perm (Fin 4),
        (∃ a b c d : Bool,
          ρ = ((if a then Equiv.swap 0 1 else 1) * (if b then Equiv.swap 2 3 else 1)) * 1 *
              ((if c then Equiv.swap 0 1 else 1) * (if d then Equiv.swap 2 3 else 1)) ∧
          (ρ 0 = 0 ∨ ρ 0 = 1) ∧ (ρ 1 = 0 ∨ ρ 1 = 1)) ∨
        (∃ a b c d : Bool,
          ρ = ((if a then Equiv.swap 0 1 else 1) * (if b then Equiv.swap 2 3 else 1)) *
              (Equiv.swap 0 2 * Equiv.swap 1 3) *
              ((if c then Equiv.swap 0 1 else 1) * (if d then Equiv.swap 2 3 else 1)) ∧
          (ρ 0 = 2 ∨ ρ 0 = 3) ∧ (ρ 1 = 2 ∨ ρ 1 = 3)) ∨
        (∃ a b c d : Bool,
          ρ = ((if a then Equiv.swap 0 1 else 1) * (if b then Equiv.swap 2 3 else 1)) *
              (Equiv.swap 1 2) *
              ((if c then Equiv.swap 0 1 else 1) * (if d then Equiv.swap 2 3 else 1)) ∧
          ¬((ρ 0 = 0 ∨ ρ 0 = 1) ∧ (ρ 1 = 0 ∨ ρ 1 = 1)) ∧
          ¬((ρ 0 = 2 ∨ ρ 0 = 3) ∧ (ρ 1 = 2 ∨ ρ 1 = 3))) := by
      decide
    rcases horbit ρ with ⟨a, b, c, d, hρ, hc1⟩ | ⟨a, b, c, d, hρ, hc2⟩ | ⟨a, b, c, d, hρ, hnc1, hnc2⟩
    · rw [hρ, hcase a b c d 1, hF_id]
      simp only [val, ← hρ, hc1, and_self, ↓reduceIte]
    · rw [hρ, hcase a b c d _, hF_rm]
      have hnc1 : ¬((ρ 0 = 0 ∨ ρ 0 = 1) ∧ (ρ 1 = 0 ∨ ρ 1 = 1)) := by
        rcases hc2.1 with h | h <;> simp [h]
      simp only [val, ← hρ, hnc1, hc2, and_self, ↓reduceIte]
    · rw [hρ, hcase a b c d _, hF_ric]
      simp only [val, ← hρ, hnc1, hnc2, ↓reduceIte]
  have hsum_val : (∑ ρ : Equiv.Perm (Fin 4), F ρ) = 4 * S_sc + 4 * S_rm + 16 * (-S_ric) := by
    simp_rw [hF_eq]
    have hcnt1 : (Finset.univ.filter fun ρ : Equiv.Perm (Fin 4) =>
        (ρ 0 = 0 ∨ ρ 0 = 1) ∧ (ρ 1 = 0 ∨ ρ 1 = 1)).card = 4 := by decide
    have hcnt2 : (Finset.univ.filter fun ρ : Equiv.Perm (Fin 4) =>
        (ρ 0 = 2 ∨ ρ 0 = 3) ∧ (ρ 1 = 2 ∨ ρ 1 = 3)).card = 4 := by decide
    have hcnt3 : (Finset.univ.filter fun ρ : Equiv.Perm (Fin 4) =>
        ¬((ρ 0 = 0 ∨ ρ 0 = 1) ∧ (ρ 1 = 0 ∨ ρ 1 = 1)) ∧
        ¬((ρ 0 = 2 ∨ ρ 0 = 3) ∧ (ρ 1 = 2 ∨ ρ 1 = 3))).card = 16 := by decide
    have hsum_ite : ∀ (p q : Equiv.Perm (Fin 4) → Prop) [DecidablePred p] [DecidablePred q],
        (∀ ρ, p ρ → ¬ q ρ) →
        (∑ ρ : Equiv.Perm (Fin 4), if p ρ then S_sc else if q ρ then S_rm else -S_ric) =
        ((Finset.univ.filter p).card : ℝ) * S_sc +
        ((Finset.univ.filter q).card : ℝ) * S_rm +
        ((Finset.univ.filter fun ρ => ¬ p ρ ∧ ¬ q ρ).card : ℝ) * (-S_ric) := by
      intro p q _ _ hdisj
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
      have hA : ∑ ρ ∈ Finset.univ.filter p, (if p ρ then S_sc else if q ρ then S_rm else -S_ric) =
          ((Finset.univ.filter p).card : ℝ) * S_sc := by
        rw [Finset.sum_congr rfl fun ρ hρ => if_pos (Finset.mem_filter.mp hρ).2]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hA, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun ρ => ¬ p ρ) q]
      have hB : ∑ ρ ∈ (Finset.univ.filter fun ρ => ¬ p ρ).filter q,
          (if p ρ then S_sc else if q ρ then S_rm else -S_ric) =
          ((Finset.univ.filter q).card : ℝ) * S_rm := by
        have hf : (Finset.univ.filter fun ρ => ¬ p ρ).filter q = Finset.univ.filter q := by
          ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun hq => ⟨fun hp => hdisj ρ hp hq, hq⟩⟩
        rw [hf]
        have hcon : ∑ ρ ∈ Finset.univ.filter q, (if p ρ then S_sc else if q ρ then S_rm else -S_ric) =
            ∑ _ρ ∈ Finset.univ.filter q, S_rm := by
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          have hq := (Finset.mem_filter.mp hρ).2
          have hnp : ¬ p ρ := fun hp => hdisj ρ hp hq
          simp [hnp, hq]
        rw [hcon]; simp [Finset.sum_const, nsmul_eq_mul]
      have hC : ∑ ρ ∈ (Finset.univ.filter fun ρ => ¬ p ρ).filter (fun ρ => ¬ q ρ),
          (if p ρ then S_sc else if q ρ then S_rm else -S_ric) =
          ((Finset.univ.filter fun ρ => ¬ p ρ ∧ ¬ q ρ).card : ℝ) * (-S_ric) := by
        have hf : (Finset.univ.filter fun ρ => ¬ p ρ).filter (fun ρ => ¬ q ρ) =
            Finset.univ.filter fun ρ => ¬ p ρ ∧ ¬ q ρ := by
          ext ρ; simp [Finset.mem_filter]
        rw [hf]
        have hcon : ∑ ρ ∈ Finset.univ.filter (fun ρ => ¬ p ρ ∧ ¬ q ρ),
            (if p ρ then S_sc else if q ρ then S_rm else -S_ric) =
            ∑ _ρ ∈ Finset.univ.filter (fun ρ => ¬ p ρ ∧ ¬ q ρ), (-S_ric) := by
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          have ⟨hnp, hnq⟩ := (Finset.mem_filter.mp hρ).2
          simp [hnp, hnq]
        rw [hcon]; simp [Finset.sum_const, nsmul_eq_mul]
      rw [hB, hC]; ring
    have hd : ∀ ρ : Equiv.Perm (Fin 4),
        ((ρ 0 = 0 ∨ ρ 0 = 1) ∧ (ρ 1 = 0 ∨ ρ 1 = 1)) →
        ¬((ρ 0 = 2 ∨ ρ 0 = 3) ∧ (ρ 1 = 2 ∨ ρ 1 = 3)) := by
      intro ρ h1 h2; rcases h1.1 with h | h <;> simp [h] at h2
    rw [show (∑ ρ : Equiv.Perm (Fin 4), val ρ) = _ from hsum_ite _ _ hd, hcnt1, hcnt2, hcnt3]
    norm_num
  change (∑ ρ : Equiv.Perm (Fin 4), F ρ) = 4 * (S_rm - 4 * S_ric + S_sc)
  rw [hsum_val]; ring

/-- Orthonormal Berger bound: `|sec| ≤ 1` implies `|R i j k l| ≤ 3` for all `i, j, k, l`. -/
private lemma berger_orthonormal_entry_bound (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h1 : ∀ i j k l, R i j k l = -R j i k l)
    (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l = R k l i j)
    (hb : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (hsec : ∀ v w : Fin 4 → ℝ,
      |∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, R i j k l * v i * w j * w k * v l| ≤
        (∑ i : Fin 4, (v i)^2) * (∑ j : Fin 4, (w j)^2) - (∑ i : Fin 4, v i * w i)^2) :
    ∀ i j k l : Fin 4, |R i j k l| ≤ 3 := by
  let Q (v w : Fin 4 → ℝ) : ℝ :=
    ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, R i j k l * v i * w j * w k * v l
  let e : Fin 4 → Fin 4 → ℝ := fun a x => if x = a then 1 else 0
  have hQ_basis : ∀ a b : Fin 4, Q (e a) (e b) = R a b b a := by
    intro a b
    simp only [Q, e]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro l _ hl; simp [hl]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro j _ hj; simp [hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi; simp [hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdiag : ∀ i j : Fin 4, |R i j j i| ≤ 1 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h0 : R i i i i = 0 := by linarith [h1 i i i i]
      rw [h0, abs_zero]; norm_num
    · have h := hsec (e i) (e j)
      change |Q (e i) (e j)| ≤ _ at h
      rw [hQ_basis] at h
      have hnorm : ∀ a : Fin 4, ∑ x : Fin 4, (e a x)^2 = 1 := fun a => by
        rw [Finset.sum_eq_single a] <;> simp [e]
      have hdot : ∑ x : Fin 4, e i x * e j x = 0 := by
        rw [Finset.sum_eq_single i]
        · simp [e, hij]
        · intro x _ hx; simp [e, hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hnorm, hnorm, hdot] at h
      linarith
  have hQ_add_w : ∀ v w₁ w₂ : Fin 4 → ℝ,
      Q v (w₁ + w₂) - Q v (w₁ - w₂) =
        4 * ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          R i j k l * v i * w₁ j * w₂ k * v l := by
    intro v w₁ w₂
    have hsym : ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        R i j k l * v i * w₂ j * w₁ k * v l =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        R i j k l * v i * w₁ j * w₂ k * v l := by
      have hRrev : ∀ i j k l, R l k j i = R i j k l := fun i j k l => by
        rw [h3 l k j i, h1 j i l k, h2 i j l k]; ring
      let sw : (Fin 4 → Fin 4) ≃ (Fin 4 → Fin 4) :=
        { toFun := fun I => vec4 (I 3) (I 2) (I 1) (I 0)
          invFun := fun I => vec4 (I 3) (I 2) (I 1) (I 0)
          left_inv := fun I => by ext k; fin_cases k <;> rfl
          right_inv := fun I => by ext k; fin_cases k <;> rfl }
      rw [← sum_fin4_fun (fun i j k l => R i j k l * v i * w₂ j * w₁ k * v l),
          ← sum_fin4_fun (fun i j k l => R i j k l * v i * w₁ j * w₂ k * v l)]
      refine Fintype.sum_equiv sw _ _ fun I => ?_
      change R (I 0) (I 1) (I 2) (I 3) * v (I 0) * w₂ (I 1) * w₁ (I 2) * v (I 3) =
        R (I 3) (I 2) (I 1) (I 0) * v (I 3) * w₁ (I 2) * w₂ (I 1) * v (I 0)
      rw [hRrev (I 0) (I 1) (I 2) (I 3)]; ring
    simp only [Q, Pi.add_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
    have hexp : ∀ i j k l : Fin 4,
        R i j k l * v i * (w₁ j + w₂ j) * (w₁ k + w₂ k) * v l -
        R i j k l * v i * (w₁ j - w₂ j) * (w₁ k - w₂ k) * v l =
        2 * (R i j k l * v i * w₁ j * w₂ k * v l) +
        2 * (R i j k l * v i * w₂ j * w₁ k * v l) := fun _ _ _ _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsym]; ring
  have hnorm_add : ∀ a b : Fin 4, a ≠ b → ∀ s : ℝ, s^2 = 1 →
      ∑ x : Fin 4, (e a x + s * e b x)^2 = 2 := by
    intro a b hab s hs
    have hx : ∀ x, (e a x + s * e b x)^2 = (e a x)^2 + 2 * s * (e a x * e b x) + s^2 * (e b x)^2 := fun _ => by ring
    simp_rw [hx, Finset.sum_add_distrib, ← Finset.mul_sum]
    have ha1 : ∑ x : Fin 4, (e a x)^2 = 1 := by rw [Finset.sum_eq_single a] <;> simp [e]
    have hb1 : ∑ x : Fin 4, (e b x)^2 = 1 := by rw [Finset.sum_eq_single b] <;> simp [e]
    have hab0 : ∑ x : Fin 4, e a x * e b x = 0 := by
      rw [Finset.sum_eq_single a]
      · simp [e, hab]
      · intro x _ hx; simp [e, hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [ha1, hb1, hab0, hs]; ring
  have h3ind : ∀ i j k : Fin 4, |R i j k i| ≤ 1 := by
    intro i j k
    by_cases hjk : j = k
    · subst hjk; exact hdiag i j
    by_cases hij : i = j
    · subst hij; have h0 : R i i k i = 0 := by linarith [h1 i i k i]
      rw [h0, abs_zero]; norm_num
    by_cases hik : i = k
    · subst hik; have h0 : R i j i i = 0 := by linarith [h2 i j i i]
      rw [h0, abs_zero]; norm_num
    have hpol := hQ_add_w (e i) (e j) (e k)
    have hRHS : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        R a b c d * e i a * e j b * e k c * e i d) = R i j k i := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single k]
          · rw [Finset.sum_eq_single i]
            · simp [e]
            · intro d _ hd; simp [e, hd]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro c _ hc; simp [e, hc]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro b _ hb; simp [e, hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a _ ha; simp [e, ha]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hRHS] at hpol
    have hbp : |Q (e i) (e j + e k)| ≤ 2 := by
      have h := hsec (e i) (e j + e k)
      change |Q (e i) (e j + e k)| ≤ _ at h
      have h1' : ∑ x : Fin 4, (e i x)^2 = 1 := by rw [Finset.sum_eq_single i] <;> simp [e]
      have h2' : ∑ x : Fin 4, ((e j + e k) x)^2 = 2 := by
        simpa using hnorm_add j k hjk 1 (by norm_num)
      have h3' : ∑ x : Fin 4, e i x * (e j + e k) x = 0 := by
        rw [Finset.sum_eq_single i]
        · simp [e, hij, hik]
        · intro x _ hx; simp [e, hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1', h2', h3'] at h; linarith
    have hbm : |Q (e i) (e j - e k)| ≤ 2 := by
      have h := hsec (e i) (e j - e k)
      change |Q (e i) (e j - e k)| ≤ _ at h
      have h1' : ∑ x : Fin 4, (e i x)^2 = 1 := by rw [Finset.sum_eq_single i] <;> simp [e]
      have h2' : ∑ x : Fin 4, ((e j - e k) x)^2 = 2 := by
        simpa [sub_eq_add_neg] using hnorm_add j k hjk (-1) (by norm_num)
      have h3' : ∑ x : Fin 4, e i x * (e j - e k) x = 0 := by
        rw [Finset.sum_eq_single i]
        · simp [e, hij, hik]
        · intro x _ hx; simp [e, hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1', h2', h3'] at h; linarith
    have htri : |4 * R i j k i| ≤ 4 := by
      rw [← hpol]
      exact (abs_sub _ _).trans (by linarith)
    rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num] at htri
    linarith
  have h4ind_pair : ∀ i j k l : Fin 4,
      i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      |R i j k l + R i k j l| ≤ 4 := by
    intro i j k l hij hik hil hjk hjl hkl
    have hpol1 := hQ_add_w (e i + e l) (e j) (e k)
    have hpol2 := hQ_add_w (e i - e l) (e j) (e k)
    have hdiff : (Q (e i + e l) (e j + e k) - Q (e i + e l) (e j - e k)) -
        (Q (e i - e l) (e j + e k) - Q (e i - e l) (e j - e k)) =
        8 * (R i j k l + R i k j l) := by
      rw [hpol1, hpol2]
      have hS : ∀ s : ℝ,
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            R a b c d * (e i a + s * e l a) * e j b * e k c * (e i d + s * e l d)) =
          R i j k i + s * R i j k l + s * R l j k i + s^2 * R l j k l := by
        intro s
        have hbc : ∀ a d : Fin 4,
            (∑ b : Fin 4, ∑ c : Fin 4, R a b c d * (e i a + s * e l a) * e j b * e k c * (e i d + s * e l d)) =
            R a j k d * (e i a + s * e l a) * (e i d + s * e l d) := by
          intro a d
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single k]
            · simp [e]
            · intro c _ hc; simp [e, hc]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro b _ hb; refine Finset.sum_eq_zero fun c _ => by simp [e, hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hbc' : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            R a b c d * (e i a + s * e l a) * e j b * e k c * (e i d + s * e l d)) =
            ∑ a : Fin 4, ∑ d : Fin 4, R a j k d * (e i a + s * e l a) * (e i d + s * e l d) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]; conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_comm]; exact hbc a d
        rw [hbc']
        have h2s : ∀ f : Fin 4 → ℝ, ∑ a : Fin 4, f a * (e i a + s * e l a) = f i + s * f l := by
          intro f
          have : ∀ a, f a * (e i a + s * e l a) = f a * e i a + s * f a * e l a := fun _ => by ring
          simp_rw [this, Finset.sum_add_distrib]
          have hA : ∑ a : Fin 4, f a * e i a = f i := by
            rw [Finset.sum_eq_single i]
            · simp [e]
            · intro a _ ha; simp [e, ha]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hB : ∑ a : Fin 4, s * f a * e l a = s * f l := by
            rw [Finset.sum_eq_single l]
            · simp [e]
            · intro a _ ha; simp [e, ha]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hA, hB]
        have h1s : ∀ a : Fin 4, ∑ d : Fin 4, R a j k d * (e i a + s * e l a) * (e i d + s * e l d) =
            (R a j k i + s * R a j k l) * (e i a + s * e l a) := by
          intro a
          have := h2s (fun d => R a j k d * (e i a + s * e l a))
          rw [this]; ring
        simp_rw [h1s]
        rw [h2s (fun a => R a j k i + s * R a j k l)]
        ring
      have hplus := hS 1
      have hminus := hS (-1)
      have hRrev : R l j k i = R i k j l := by
        rw [h3 l j k i, h1 k i l j, h2 i k l j]; ring
      have hp1 : ∀ a, (e i + e l) a = e i a + 1 * e l a := fun a => by simp
      have hm1 : ∀ a, (e i - e l) a = e i a + (-1) * e l a := fun a => by simp [sub_eq_add_neg]
      simp_rw [hp1, hm1]
      rw [hplus, hminus, hRrev]; ring
    have hbd : ∀ s₁ s₂ : ℝ, s₁^2 = 1 → s₂^2 = 1 →
        |Q (fun x => e i x + s₁ * e l x) (fun x => e j x + s₂ * e k x)| ≤ 4 := by
      intro s₁ s₂ hs₁ hs₂
      have h := hsec (fun x => e i x + s₁ * e l x) (fun x => e j x + s₂ * e k x)
      change |Q _ _| ≤ _ at h
      have hn1 := hnorm_add i l hil s₁ hs₁
      have hn2 := hnorm_add j k hjk s₂ hs₂
      have hdot : ∑ x : Fin 4, (e i x + s₁ * e l x) * (e j x + s₂ * e k x) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hxi : x = i
        · subst hxi; simp [e, hij, hik]
        · by_cases hxl : x = l
          · subst hxl; simp [e, hjl.symm, hkl.symm]
          · simp [e, hxi, hxl]
      rw [hn1, hn2, hdot] at h; linarith
    have hb1 := hbd 1 1 (by norm_num) (by norm_num)
    have hb2 := hbd 1 (-1) (by norm_num) (by norm_num)
    have hb3 := hbd (-1) 1 (by norm_num) (by norm_num)
    have hb4 := hbd (-1) (-1) (by norm_num) (by norm_num)
    have hfun : ∀ (a b : Fin 4),
        (fun x => e a x + 1 * e b x) = e a + e b ∧
        (fun x => e a x + (-1) * e b x) = e a - e b := fun a b => by
      constructor <;> ext x <;> simp [sub_eq_add_neg]
    rw [(hfun i l).1, (hfun j k).1] at hb1
    rw [(hfun i l).1, (hfun j k).2] at hb2
    rw [(hfun i l).2, (hfun j k).1] at hb3
    rw [(hfun i l).2, (hfun j k).2] at hb4
    have htri : |8 * (R i j k l + R i k j l)| ≤ 16 := by
      rw [← hdiff]
      have ha := abs_sub (Q (e i + e l) (e j + e k) - Q (e i + e l) (e j - e k))
        (Q (e i - e l) (e j + e k) - Q (e i - e l) (e j - e k))
      have ha1 := abs_sub (Q (e i + e l) (e j + e k)) (Q (e i + e l) (e j - e k))
      have ha2 := abs_sub (Q (e i - e l) (e j + e k)) (Q (e i - e l) (e j - e k))
      linarith
    rw [abs_mul, show |(8 : ℝ)| = 8 by norm_num] at htri
    linarith
  intro i j k l
  by_cases hij : i = j
  · subst hij; have h0 : R i i k l = 0 := by linarith [h1 i i k l]
    rw [h0, abs_zero]; norm_num
  by_cases hkl : k = l
  · subst hkl; have h0 : R i j k k = 0 := by linarith [h2 i j k k]
    rw [h0, abs_zero]; norm_num
  by_cases hil : i = l
  · subst hil; exact (h3ind i j k).trans (by norm_num)
  by_cases hik : i = k
  · subst hik; rw [h2 i j i l, abs_neg]; exact (h3ind i j l).trans (by norm_num)
  by_cases hjl : j = l
  · subst hjl; rw [h1 i j k j, abs_neg]; exact (h3ind j i k).trans (by norm_num)
  by_cases hjk : j = k
  · subst hjk; rw [h1 i j j l, h2 j i j l, neg_neg]; exact (h3ind j i l).trans (by norm_num)
  have hp1 := h4ind_pair i j k l hij hik hil hjk hjl hkl
  have hB1 : R i j k l + R j k i l + R k i j l = 0 := hb i j k l
  have hB2 : R j k i l = -R i l k j := by rw [h3 j k i l, h2 i l j k]
  have hB3 : R k i j l = -R i k j l := h1 k i j l
  have hp3 := h4ind_pair i j l k hij hil hik hjl hjk (Ne.symm hkl)
  have hR1 : R i j l k = -R i j k l := h2 i j l k
  have hR2 : R i l j k = -R i l k j := h2 i l j k
  rw [hR1, hR2, show -R i j k l + -R i l k j = -(R i j k l + R i l k j) by ring, abs_neg] at hp3
  have h3R : 3 * R i j k l = (R i j k l + R i k j l) + (R i j k l + R i l k j) := by linarith
  have h3abs : |3 * R i j k l| ≤ 8 := by
    rw [h3R]
    exact (abs_add_le _ _).trans (by linarith)
  rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num] at h3abs
  linarith

end LinearAlgebra


-- Part B: Coordinate calculus, Jacobi formula, curvature symmetries, second Bianchi,
-- chart transformation laws, and 4D Gauss-Bonnet variational divergence identity.

section CoordinateCalculus

private def basisVec (i : Fin 4) : Coordinates := EuclideanSpace.single i 1

private lemma coord_eq_sum_basis (v : Coordinates) :
    v = ∑ i : Fin 4, v i • basisVec i := by
  ext j
  simp only [basisVec, PiLp.toLp_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [PiLp.single_apply]
  · intro i _ hi; simp [PiLp.single_apply, Ne.symm hi]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma coordDeriv_eq_fderiv (i : Fin 4) (f : Coordinates → ℝ) (z : Coordinates) :
    coordinateDerivative i f z = fderiv ℝ f z (basisVec i) := rfl

private lemma coordDeriv_congr {i : Fin 4} {f g : Coordinates → ℝ} {z : Coordinates}
    (h : f =ᶠ[𝓝 z] g) : coordinateDerivative i f z = coordinateDerivative i g z := by
  simp only [coordinateDerivative, h.fderiv_eq]

private lemma coordDeriv_const (i : Fin 4) (c : ℝ) (z : Coordinates) :
    coordinateDerivative i (fun _ => c) z = 0 := by
  simp [coordinateDerivative]

private lemma coordDeriv_add {i : Fin 4} {f g : Coordinates → ℝ} {z : Coordinates}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    coordinateDerivative i (fun y => f y + g y) z =
      coordinateDerivative i f z + coordinateDerivative i g z := by
  simp only [coordinateDerivative, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]

private lemma coordDeriv_sub {i : Fin 4} {f g : Coordinates → ℝ} {z : Coordinates}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    coordinateDerivative i (fun y => f y - g y) z =
      coordinateDerivative i f z - coordinateDerivative i g z := by
  simp only [coordinateDerivative, fderiv_fun_sub hf hg, ContinuousLinearMap.sub_apply]

private lemma coordDeriv_mul {i : Fin 4} {f g : Coordinates → ℝ} {z : Coordinates}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    coordinateDerivative i (fun y => f y * g y) z =
      f z * coordinateDerivative i g z + g z * coordinateDerivative i f z := by
  have h := (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv
  simp only [coordinateDerivative, h, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]

private lemma coordDeriv_const_mul {i : Fin 4} {f : Coordinates → ℝ} {z : Coordinates} (c : ℝ)
    (hf : DifferentiableAt ℝ f z) :
    coordinateDerivative i (fun y => c * f y) z = c * coordinateDerivative i f z := by
  rw [coordDeriv_mul (differentiableAt_const c) hf, coordDeriv_const, mul_zero, add_zero]

private lemma coordDeriv_sum {ι : Type*} (s : Finset ι) {i : Fin 4}
    {f : ι → Coordinates → ℝ} {z : Coordinates}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) z) :
    coordinateDerivative i (fun y => ∑ k ∈ s, f k y) z =
      ∑ k ∈ s, coordinateDerivative i (f k) z := by
  have h := (HasFDerivAt.fun_sum (u := s) (fun k hk => (hf k hk).hasFDerivAt)).fderiv
  simp only [coordinateDerivative, h, ContinuousLinearMap.sum_apply]

private lemma coordDeriv_comm {i j : Fin 4} {f : Coordinates → ℝ} {z : Coordinates}
    (hf : ContDiffAt ℝ 2 f z) :
    coordinateDerivative i (coordinateDerivative j f) z =
      coordinateDerivative j (coordinateDerivative i f) z := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  have h1 : ∀ a b : Fin 4, coordinateDerivative a (coordinateDerivative b f) z =
      fderiv ℝ (fderiv ℝ f) z (basisVec a) (basisVec b) := by
    intro a b
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hf.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun y => (ContinuousLinearMap.apply ℝ ℝ (basisVec b)) (fderiv ℝ f y))
        ((ContinuousLinearMap.apply ℝ ℝ (basisVec b)).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ (basisVec b)).hasFDerivAt.comp z hfd.hasFDerivAt
    exact congrArg (fun L => L (basisVec a)) hcomp.fderiv
  rw [h1 i j, h1 j i]
  exact hsymm.eq (basisVec i) (basisVec j)

private lemma coordDeriv_comp {k : Fin 4} {f : Coordinates → ℝ} {τ : Coordinates → Coordinates}
    {z : Coordinates} (hf : DifferentiableAt ℝ f (τ z)) (hτ : DifferentiableAt ℝ τ z) :
    coordinateDerivative k (fun y => f (τ y)) z =
      ∑ r : Fin 4, (fderiv ℝ τ z (basisVec k) r) * coordinateDerivative r f (τ z) := by
  have hfc := fderiv_comp z hf hτ
  have hval : coordinateDerivative k (fun y => f (τ y)) z =
      fderiv ℝ f (τ z) (fderiv ℝ τ z (basisVec k)) := by
    change fderiv ℝ (f ∘ τ) z (basisVec k) = _
    rw [hfc, ContinuousLinearMap.comp_apply]
  rw [hval]
  conv_lhs => rw [coord_eq_sum_basis (fderiv ℝ τ z (basisVec k))]
  simp only [map_sum, map_smul, smul_eq_mul, coordDeriv_eq_fderiv]

private lemma contDiffAt_coordDeriv_infty {f : Coordinates → ℝ} {z : Coordinates}
    (hf : ContDiffAt ℝ ∞ f z) (i : Fin 4) :
    ContDiffAt ℝ ∞ (coordinateDerivative i f) z := by
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.fderiv_right (m := ∞) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec i)).contDiff.contDiffAt.comp z hfd

private lemma differentiableAt_mat_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Matrix (Fin 4) (Fin 4) ℝ} {x : E}
    (hG : ∀ a b, DifferentiableAt ℝ (fun y => G y a b) x) :
    DifferentiableAt ℝ (fun y => (G y).det) x := by
  have hrew : (fun y => (G y).det) = fun y =>
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin 4, G y (σ k) k := by
    ext y; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
  rw [hrew]
  refine DifferentiableAt.fun_sum fun σ _ => (differentiableAt_const _).fun_mul ?_
  have hprod : ∀ (s : Finset (Fin 4)), DifferentiableAt ℝ (fun y => ∏ k ∈ s, G y (σ k) k) x := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using (differentiableAt_const (c := (1 : ℝ)))
    | @insert k s hks ih =>
      have : (fun y => ∏ j ∈ insert k s, G y (σ j) j) = fun y => G y (σ k) k * ∏ j ∈ s, G y (σ j) j := by
        ext y; exact Finset.prod_insert hks
      rw [this]; exact (hG (σ k) k).fun_mul ih
  exact hprod Finset.univ

private lemma contDiffAt_mat_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {G : E → Matrix (Fin 4) (Fin 4) ℝ} {x : E}
    (hG : ∀ a b, ContDiffAt ℝ n (fun y => G y a b) x) :
    ContDiffAt ℝ n (fun y => (G y).det) x := by
  have hrew : (fun y => (G y).det) = fun y =>
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin 4, G y (σ k) k := by
    ext y; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
  rw [hrew]
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  have hprod : ∀ (s : Finset (Fin 4)), ContDiffAt ℝ n (fun y => ∏ k ∈ s, G y (σ k) k) x := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (contDiffAt_const (c := (1 : ℝ)))
    | @insert k s hks ih =>
      have : (fun y => ∏ j ∈ insert k s, G y (σ j) j) = fun y => G y (σ k) k * ∏ j ∈ s, G y (σ j) j := by
        ext y; exact Finset.prod_insert hks
      rw [this]; exact (hG (σ k) k).mul ih
  exact hprod Finset.univ

private lemma contDiffAt_mat_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {G : E → Matrix (Fin 4) (Fin 4) ℝ} {x : E}
    (hG : ∀ a b, ContDiffAt ℝ n (fun y => G y a b) x)
    (hdet : (G x).det ≠ 0) (a b : Fin 4) :
    ContDiffAt ℝ n (fun y => (G y)⁻¹ a b) x := by
  have hdet_cd : ContDiffAt ℝ n (fun y => (G y).det) x := contDiffAt_mat_det hG
  have hadj_cd : ContDiffAt ℝ n (fun y => (G y).adjugate a b) x := by
    have hrew : (fun y => (G y).adjugate a b) = fun y =>
        ((G y).updateRow b (Pi.single (M := fun _ => ℝ) a 1)).det := by
      ext y; rw [Matrix.adjugate_apply]
    rw [hrew]
    refine contDiffAt_mat_det fun r c => ?_
    by_cases hrb : r = b
    · subst hrb; simpa [Matrix.updateRow_self] using
        (contDiffAt_const (c := Pi.single (M := fun _ => ℝ) a (1 : ℝ) c))
    · simpa [Matrix.updateRow_ne hrb] using hG r c
  have heq : (fun y => (G y)⁻¹ a b) =ᶠ[𝓝 x] fun y => (G y).det⁻¹ * (G y).adjugate a b := by
    filter_upwards [hdet_cd.continuousAt.eventually_ne hdet] with y hy
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (ContDiffAt.mul (hdet_cd.inv hdet) hadj_cd).congr_of_eventuallyEq heq

/-- Jacobi's formula for `HasDerivAt` of `Matrix.det`. -/
private lemma hasDerivAt_mat_det {A : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {A' : Matrix (Fin 4) (Fin 4) ℝ} {t₀ : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) t₀)
    (hdet : (A t₀).det ≠ 0) :
    HasDerivAt (fun t => (A t).det)
      ((A t₀).det * ∑ a : Fin 4, ∑ b : Fin 4, (A t₀)⁻¹ a b * A' b a) t₀ := by
  let B : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun t => (A t₀)⁻¹ * (A t - A t₀)
  let B' : Matrix (Fin 4) (Fin 4) ℝ := (A t₀)⁻¹ * A'
  have hB0 : B t₀ = 0 := by simp [B]
  have hB : ∀ i j, HasDerivAt (fun t => B t i j) (B' i j) t₀ := by
    intro i j
    have : (fun t => B t i j) = fun t => ∑ k : Fin 4, (A t₀)⁻¹ i k * (A t k j - A t₀ k j) := by
      ext t; simp [B, Matrix.mul_apply]
    rw [this]
    have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun k _ =>
      ((hA k j).sub_const (A t₀ k j)).const_mul ((A t₀)⁻¹ i k)
    simpa [B', Matrix.mul_apply] using h
  have hdet_eq : ∀ t, (A t).det = (A t₀).det * (1 + B t).det := by
    intro t
    rw [← Matrix.det_mul, mul_add, mul_one]
    congr 1
    simp only [B, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mul, add_sub_cancel]
  rw [show (fun t => (A t).det) = fun t => (A t₀).det * (1 + B t).det from funext hdet_eq]
  have htr : HasDerivAt (fun t => (1 + B t).det) B'.trace t₀ := by
    have hrew : (fun t => (1 + B t).det) = fun t =>
        ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
          ∏ k : Fin 4, ((1 : Matrix (Fin 4) (Fin 4) ℝ) (σ k) k + B t (σ k) k) := by
      ext t; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by
        simp only [Units.smul_def, zsmul_eq_mul, Matrix.add_apply]
    rw [hrew]
    have hterm : ∀ σ : Equiv.Perm (Fin 4),
        HasDerivAt
          (fun t => (Equiv.Perm.sign σ : ℝ) *
            ∏ k : Fin 4, ((1 : Matrix (Fin 4) (Fin 4) ℝ) (σ k) k + B t (σ k) k))
          (if σ = 1 then B'.trace else 0) t₀ := by
      intro σ
      have hprod := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin 4)))
        (f := fun k t => (1 : Matrix (Fin 4) (Fin 4) ℝ) (σ k) k + B t (σ k) k)
        (f' := fun k => B' (σ k) k) (x := t₀)
        (fun k _ => by simpa using (hasDerivAt_const t₀ ((1 : Matrix (Fin 4) (Fin 4) ℝ) (σ k) k)).fun_add (hB (σ k) k))
      have hmul := hprod.const_mul (Equiv.Perm.sign σ : ℝ)
      have heq_val : (if σ = 1 then B'.trace else 0) =
          (Equiv.Perm.sign σ : ℝ) * ∑ k ∈ Finset.univ,
            (∏ j ∈ Finset.univ.erase k, ((1 : Matrix (Fin 4) (Fin 4) ℝ) (σ j) j + B t₀ (σ j) j)) * B' (σ k) k := by
        simp only [hB0, Matrix.zero_apply, add_zero]
        by_cases hσ : σ = 1
        · subst hσ
          simp only [↓reduceIte, map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
            id_eq, Matrix.trace, Matrix.diag]
          refine Finset.sum_congr rfl fun k _ => ?_
          have h1 : (∏ j ∈ Finset.univ.erase k, (1 : Matrix (Fin 4) (Fin 4) ℝ) ((1 : Equiv.Perm (Fin 4)) j) j) = 1 :=
            Finset.prod_eq_one fun j _ => Matrix.one_apply_eq j
          rw [h1, one_mul]
        · simp only [hσ, ↓reduceIte]
          symm; rw [mul_eq_zero]; right
          refine Finset.sum_eq_zero fun k _ => ?_
          have hex : ∃ j ∈ Finset.univ.erase k, σ j ≠ j := by
            by_contra hall; push Not at hall; apply hσ; refine Equiv.ext fun m => ?_
            change σ m = m
            by_cases hmk : m = k
            · subst hmk; by_contra hne
              have hne' : σ (σ m) ≠ σ m := fun h => hne (σ.injective h)
              exact hne' (hall (σ m) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩))
            · exact hall m (Finset.mem_erase.mpr ⟨hmk, Finset.mem_univ _⟩)
          rcases hex with ⟨j, hj, hσj⟩
          have hp0 : (∏ i ∈ Finset.univ.erase k, (1 : Matrix (Fin 4) (Fin 4) ℝ) (σ i) i) = 0 :=
            Finset.prod_eq_zero hj (Matrix.one_apply_ne hσj)
          rw [hp0, zero_mul]
      rw [heq_val]; exact hmul
    simpa using HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin 4)))) (fun σ _ => hterm σ)
  simpa [B', Matrix.trace, Matrix.diag, Matrix.mul_apply] using htr.const_mul (A t₀).det

private lemma coordDeriv_mat_det {G : MetricCoefficients} {z : Coordinates} {i : Fin 4}
    (hG : ∀ a b, DifferentiableAt ℝ (fun y => G y a b) z)
    (hdet : (G z).det ≠ 0) :
    coordinateDerivative i (fun y => (G y).det) z =
      (G z).det * ∑ a : Fin 4, ∑ b : Fin 4, (G z)⁻¹ a b * coordinateDerivative i (fun y => G y b a) z := by
  let γ : ℝ → Coordinates := fun t => z + t • basisVec i
  have hγ0 : γ 0 = z := by simp [γ]
  have hγ : HasDerivAt γ (basisVec i) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec i))
    simpa [γ] using h1
  have hA : ∀ a b, HasDerivAt (fun t => G (γ t) a b) (coordinateDerivative i (fun y => G y a b) z) 0 := by
    intro a b
    have h1 : HasFDerivAt (fun y => G y a b) (fderiv ℝ (fun y => G y a b) z) (γ 0) := by
      rw [hγ0]; exact (hG a b).hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) hγ
  have hdet_d := hasDerivAt_mat_det hA (by rw [hγ0]; exact hdet)
  have hdet_cd : DifferentiableAt ℝ (fun y => (G y).det) z := differentiableAt_mat_det hG
  have hdet_f : HasFDerivAt (fun y => (G y).det) (fderiv ℝ (fun y => (G y).det) z) (γ 0) := by
    rw [hγ0]; exact hdet_cd.hasFDerivAt
  have hcomp := hdet_f.comp_hasDerivAt (0 : ℝ) hγ
  have heq := hcomp.unique hdet_d
  simpa [hγ0, coordinateDerivative, basisVec] using heq

private lemma coordDeriv_inv_sqrt_det {G : MetricCoefficients} {z : Coordinates} {i : Fin 4}
    (hG : ∀ a b, DifferentiableAt ℝ (fun y => G y a b) z)
    (hdet : 0 < (G z).det) :
    coordinateDerivative i (fun y => (Real.sqrt (G y).det)⁻¹) z =
      -(1 / 2 : ℝ) * (Real.sqrt (G z).det)⁻¹ *
        ∑ a : Fin 4, ∑ b : Fin 4, (G z)⁻¹ a b * coordinateDerivative i (fun y => G y b a) z := by
  have hdet_diff : DifferentiableAt ℝ (fun y => (G y).det) z := differentiableAt_mat_det hG
  have hsq : HasDerivAt (fun u : ℝ => (Real.sqrt u)⁻¹)
      (-(1 / 2 : ℝ) * (Real.sqrt (G z).det)⁻¹ * ((G z).det)⁻¹) (G z).det := by
    have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (G z).det)) (G z).det :=
      Real.hasDerivAt_sqrt hdet.ne'
    have h2 : HasDerivAt (fun u => (Real.sqrt u)⁻¹)
        (-(1 / (2 * Real.sqrt (G z).det)) / (Real.sqrt (G z).det)^2) (G z).det :=
      h1.inv (Real.sqrt_pos.mpr hdet).ne'
    convert h2 using 1
    have hsne : Real.sqrt (G z).det ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
    have hsq' : (Real.sqrt (G z).det)^2 = (G z).det := Real.sq_sqrt hdet.le
    rw [hsq']
    field_simp [hsne, hdet.ne']
  have hcomp := hsq.comp_hasFDerivAt z hdet_diff.hasFDerivAt
  have hval : coordinateDerivative i (fun y => (Real.sqrt (G y).det)⁻¹) z =
      (-(1 / 2 : ℝ) * (Real.sqrt (G z).det)⁻¹ * (G z).det⁻¹) * coordinateDerivative i (fun y => (G y).det) z := by
    have h1 := congrArg (fun L => L (basisVec i)) hcomp.fderiv
    simpa [coordinateDerivative, basisVec, Function.comp_def, smul_eq_mul] using h1
  rw [hval, coordDeriv_mat_det hG hdet.ne']
  field_simp [hdet.ne']

private lemma coordDeriv_mat_inv {G : MetricCoefficients} {z : Coordinates} {i a b : Fin 4}
    (hG : ∀ r c, ContDiffAt ℝ 1 (fun y => G y r c) z)
    (hdet : (G z).det ≠ 0) :
    coordinateDerivative i (fun y => (G y)⁻¹ a b) z =
      -∑ c : Fin 4, ∑ d : Fin 4,
        (G z)⁻¹ a c * coordinateDerivative i (fun y => G y c d) z * (G z)⁻¹ d b := by
  have hGdiff : ∀ r c, DifferentiableAt ℝ (fun y => G y r c) z := fun r c =>
    (hG r c).differentiableAt (by simp)
  have hIdiff : ∀ r c, DifferentiableAt ℝ (fun y => (G y)⁻¹ r c) z := fun r c =>
    (contDiffAt_mat_inv hG hdet r c).differentiableAt (by simp)
  have hdet_cont : ContinuousAt (fun y => (G y).det) z :=
    (contDiffAt_mat_det hG).continuousAt
  have hprod : ∀ e : Fin 4,
      ∑ d : Fin 4, (G z)⁻¹ a d * coordinateDerivative i (fun y => G y d e) z +
      ∑ d : Fin 4, coordinateDerivative i (fun y => (G y)⁻¹ a d) z * G z d e = 0 := by
    intro e
    have hev : (fun y => ∑ d : Fin 4, (G y)⁻¹ a d * G y d e) =ᶠ[𝓝 z]
        fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ) a e := by
      filter_upwards [hdet_cont.eventually_ne hdet] with y hy
      have hmul : (G y)⁻¹ * G y = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy)
      simpa [Matrix.mul_apply] using congrFun (congrFun hmul a) e
    have h0 : coordinateDerivative i (fun y => ∑ d : Fin 4, (G y)⁻¹ a d * G y d e) z = 0 := by
      rw [coordDeriv_congr hev, coordDeriv_const]
    rw [coordDeriv_sum Finset.univ (fun d _ => (hIdiff a d).fun_mul (hGdiff d e))] at h0
    have hexp : ∀ d : Fin 4,
        coordinateDerivative i (fun y => (G y)⁻¹ a d * G y d e) z =
        (G z)⁻¹ a d * coordinateDerivative i (fun y => G y d e) z +
        coordinateDerivative i (fun y => (G y)⁻¹ a d) z * G z d e := by
      intro d; rw [coordDeriv_mul (hIdiff a d) (hGdiff d e)]; ring
    simp_rw [hexp, Finset.sum_add_distrib] at h0
    exact h0
  have hmul_sum :
      ∑ e : Fin 4, (∑ d : Fin 4, coordinateDerivative i (fun y => (G y)⁻¹ a d) z * G z d e) * (G z)⁻¹ e b =
      coordinateDerivative i (fun y => (G y)⁻¹ a b) z := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ d : Fin 4, ∑ e : Fin 4, coordinateDerivative i (fun y => (G y)⁻¹ a d) z * G z d e * (G z)⁻¹ e b
        = ∑ d : Fin 4, coordinateDerivative i (fun y => (G y)⁻¹ a d) z *
            ∑ e : Fin 4, G z d e * (G z)⁻¹ e b := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ d : Fin 4, coordinateDerivative i (fun y => (G y)⁻¹ a d) z *
            (1 : Matrix (Fin 4) (Fin 4) ℝ) d b := by
          have h1 : G z * (G z)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
          refine Finset.sum_congr rfl fun d _ => ?_
          congr 1; simpa [Matrix.mul_apply] using congrFun (congrFun h1 d) b
      _ = coordinateDerivative i (fun y => (G y)⁻¹ a b) z := by
          rw [Finset.sum_eq_single b]
          · simp [Matrix.one_apply_eq]
          · intro d _ hdb; simp [Matrix.one_apply_ne hdb]
          · intro h; exact (h (Finset.mem_univ _)).elim
  rw [← hmul_sum]
  have hneg : ∀ e : Fin 4,
      (∑ d : Fin 4, coordinateDerivative i (fun y => (G y)⁻¹ a d) z * G z d e) * (G z)⁻¹ e b =
      -(∑ c : Fin 4, (G z)⁻¹ a c * coordinateDerivative i (fun y => G y c e) z * (G z)⁻¹ e b) := by
    intro e
    have he := hprod e
    have h1 : ∑ d : Fin 4, coordinateDerivative i (fun y => (G y)⁻¹ a d) z * G z d e =
        -(∑ c : Fin 4, (G z)⁻¹ a c * coordinateDerivative i (fun y => G y c e) z) := by linarith
    rw [h1, neg_mul, Finset.sum_mul]
  simp_rw [hneg, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

end CoordinateCalculus

section LocalRiemannianGeometry

private def IsSmoothMetricAt (G : MetricCoefficients) (z : Coordinates) : Prop :=
  (∀ a b, ContDiffAt ℝ ∞ (fun y => G y a b) z) ∧
  (∀ᶠ y in 𝓝 z, (G y).IsSymm ∧ ∀ a b : Fin 4, ContDiffAt ℝ ∞ (fun w => G w a b) y) ∧
  (G z).PosDef

private lemma IsSmoothMetricAt.det_pos {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) : 0 < (G z).det := by
  rcases posDef_exists_factor h.2.2 with ⟨M, hM, hG⟩
  rw [hG, Matrix.det_mul, Matrix.det_transpose]
  exact mul_self_pos.mpr (isUnit_iff_ne_zero.mp hM)

private lemma IsSmoothMetricAt.symm {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) : (G z).IsSymm := h.2.1.self_of_nhds.1

private lemma IsSmoothMetricAt.inv_symm {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) : (G z)⁻¹.IsSymm := by
  have h1 := h.2.2.inv.isHermitian
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.IsSymm] using h1


-- Part B2: Local Riemannian geometry, curvature symmetries, second Bianchi,
-- general-metric Pfaffian = Gauss-Bonnet, Einstein simplification, Berger bound.

private lemma posDef_of_near_lam {G₀ G : Matrix (Fin 4) (Fin 4) ℝ}
    (hG₀ : G₀.PosDef) (hGsym : G.IsSymm)
    (hnear : ∀ i j, |G i j - G₀ i j| <
      (Finset.univ.inf' Finset.univ_nonempty hG₀.isHermitian.eigenvalues) / 32) :
    G.PosDef := by
  have hH := hG₀.isHermitian
  let ev : Fin 4 → ℝ := hH.eigenvalues
  let lam : ℝ := Finset.univ.inf' Finset.univ_nonempty ev
  have hlam : 0 < lam := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hG₀.eigenvalues_pos i
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hGsym) ?_
  intro x hx
  let U : Matrix (Fin 4) (Fin 4) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ)
  have hspec : G₀ = U * Matrix.diagonal ev * Uᵀ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  let y : Fin 4 → ℝ := Uᵀ.mulVec x
  have hnorm_y : ∑ i : Fin 4, (y i)^2 = ∑ i : Fin 4, (x i)^2 := by
    have h1 : y ⬝ᵥ y = x ⬝ᵥ x := by
      have hUU : U * Uᵀ = 1 := by
        have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
        simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
      calc y ⬝ᵥ y = (Uᵀ.mulVec x) ⬝ᵥ (Uᵀ.mulVec x) := rfl
        _ = (Uᵀ.mulVec x) ᵥ* Uᵀ ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec]
        _ = (U.mulVec (Uᵀ.mulVec x)) ⬝ᵥ x := by rw [Matrix.vecMul_transpose]
        _ = ((U * Uᵀ).mulVec x) ⬝ᵥ x := by rw [Matrix.mulVec_mulVec]
        _ = x ⬝ᵥ x := by rw [hUU, Matrix.one_mulVec]
    simpa [dotProduct, sq] using h1
  have hquad0 : star x ⬝ᵥ G₀.mulVec x = ∑ i : Fin 4, ev i * (y i)^2 := by
    rw [hspec]
    simp only [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, y]
    rw [Matrix.dotProduct_mulVec, show x ᵥ* U = Uᵀ.mulVec x by rw [← Matrix.vecMul_transpose]; simp]
    change y ⬝ᵥ (Matrix.diagonal ev).mulVec y = _
    simp only [y, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hlo : lam * ∑ i : Fin 4, (x i)^2 ≤ star x ⬝ᵥ G₀.mulVec x := by
    rw [hquad0, ← hnorm_y, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le ev (Finset.mem_univ i)) (sq_nonneg _)
  have hdiff : |star x ⬝ᵥ G.mulVec x - star x ⬝ᵥ G₀.mulVec x| ≤ (lam / 2) * ∑ i : Fin 4, (x i)^2 := by
    have hrew : star x ⬝ᵥ G.mulVec x - star x ⬝ᵥ G₀.mulVec x =
        ∑ i : Fin 4, ∑ j : Fin 4, (G i j - G₀ i j) * x i * x j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    calc |∑ i : Fin 4, ∑ j : Fin 4, (G i j - G₀ i j) * x i * x j|
        ≤ ∑ i : Fin 4, ∑ j : Fin 4, |(G i j - G₀ i j) * x i * x j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, (lam / 32) * ((x i)^2 + (x j)^2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have hxy : |x i| * |x j| ≤ (x i)^2 + (x j)^2 := by
            nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
          have h1 : |G i j - G₀ i j| ≤ lam / 32 := (hnear i j).le
          calc |G i j - G₀ i j| * |x i| * |x j|
              = |G i j - G₀ i j| * (|x i| * |x j|) := by ring
            _ ≤ (lam / 32) * ((x i)^2 + (x j)^2) :=
                mul_le_mul h1 hxy (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by linarith)
      _ = (lam / 4) * ∑ i : Fin 4, (x i)^2 := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          have h1 : (∑ i : Fin 4, ∑ _j : Fin 4, lam / 32 * x i ^ 2) = (lam / 8) * ∑ i : Fin 4, x i ^ 2 := by
            simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
          have h2 : (∑ _i : Fin 4, ∑ j : Fin 4, lam / 32 * x j ^ 2) = (lam / 8) * ∑ i : Fin 4, x i ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
          rw [h1, h2]; ring
      _ ≤ (lam / 2) * ∑ i : Fin 4, (x i)^2 := by
          exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hxpos : 0 < ∑ i : Fin 4, (x i)^2 := by
    have hex : ∃ i : Fin 4, x i ≠ 0 := by
      by_contra h0; push Not at h0; exact hx (funext h0)
    rcases hex with ⟨i, hi⟩
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
  have habs := abs_sub_le_iff.mp hdiff
  nlinarith

private lemma IsSmoothMetricAt.eventually {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) : ∀ᶠ y in 𝓝 z, IsSmoothMetricAt G y := by
  have hsymm : ∀ᶠ y in 𝓝 z, ∀ᶠ w in 𝓝 y, (G w).IsSymm ∧ ∀ a b, ContDiffAt ℝ ∞ (fun u => G u a b) w :=
    eventually_eventually_nhds.mpr h.2.1
  let lam : ℝ := Finset.univ.inf' Finset.univ_nonempty h.2.2.isHermitian.eigenvalues
  have hlam : 0 < lam := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => h.2.2.eigenvalues_pos i
  have hnear : ∀ᶠ y in 𝓝 z, ∀ i j : Fin 4, |G y i j - G z i j| < lam / 32 := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    have hcont : ContinuousAt (fun y => |G y i j - G z i j|) z :=
      ((h.1 i j).continuousAt.sub continuousAt_const).abs
    have h0 : |G z i j - G z i j| < lam / 32 := by simp; linarith
    exact hcont.eventually (gt_mem_nhds h0)
  filter_upwards [hsymm, h.2.1, hnear] with y h2 hsym hy_near
  exact ⟨hsym.2, h2, posDef_of_near_lam h.2.2 hsym.1 hy_near⟩

private lemma contDiffAt_christoffel {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) (a i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => christoffel G y a i j) z := by
  unfold christoffel
  refine ContDiffAt.mul contDiffAt_const (ContDiffAt.sum fun b _ => ?_)
  refine ContDiffAt.mul (contDiffAt_mat_inv h.1 h.det_pos.ne' a b) ?_
  exact ((contDiffAt_coordDeriv_infty (h.1 j b) i).add (contDiffAt_coordDeriv_infty (h.1 i b) j)).sub
    (contDiffAt_coordDeriv_infty (h.1 i j) b)

private lemma contDiffAt_curvature {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) (a i j k : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => curvature G y a i j k) z := by
  unfold curvature
  refine ((contDiffAt_coordDeriv_infty (contDiffAt_christoffel h a j k) i).sub
    (contDiffAt_coordDeriv_infty (contDiffAt_christoffel h a i k) j)).add
    (ContDiffAt.sum fun b _ => ?_)
  exact ((contDiffAt_christoffel h a i b).mul (contDiffAt_christoffel h b j k)).sub
    ((contDiffAt_christoffel h a j b).mul (contDiffAt_christoffel h b i k))

private lemma contDiffAt_curvatureCovariant {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) (I : Fin 4 → Fin 4) :
    ContDiffAt ℝ ∞ (fun y => curvatureCovariant G y I) z := by
  unfold curvatureCovariant
  exact ContDiffAt.sum fun a _ => (h.1 a (I 3)).mul (contDiffAt_curvature h a (I 0) (I 1) (I 2))

private lemma christoffel_symm {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) (a i j : Fin 4) :
    christoffel G z a i j = christoffel G z a j i := by
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  have hsym : (fun y => G y i j) =ᶠ[𝓝 z] (fun y => G y j i) := by
    filter_upwards [h.2.1] with y hy; exact hy.1.apply j i
  rw [coordDeriv_congr hsym]
  ring

private lemma metric_compat {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) (i k l : Fin 4) :
    coordinateDerivative i (fun y => G y k l) z =
      ∑ a : Fin 4, (christoffel G z a i k * G z a l + christoffel G z a i l * G z k a) := by
  have hsum_one : ∀ (c d : Fin 4),
      (∑ a : Fin 4, christoffel G z a i c * G z a d) =
      (1 / 2 : ℝ) * (coordinateDerivative i (fun y => G y c d) z +
        coordinateDerivative c (fun y => G y i d) z -
        coordinateDerivative d (fun y => G y i c) z) := by
    intro c d
    simp only [christoffel, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hmul : ∀ b : Fin 4,
        (∑ a : Fin 4, (1 / 2 : ℝ) * ((G z)⁻¹ a b *
          (coordinateDerivative i (fun y => G y c b) z +
            coordinateDerivative c (fun y => G y i b) z -
            coordinateDerivative b (fun y => G y i c) z)) * G z a d) =
        (1 / 2 : ℝ) * ((1 : Matrix (Fin 4) (Fin 4) ℝ) b d) *
          (coordinateDerivative i (fun y => G y c b) z +
            coordinateDerivative c (fun y => G y i b) z -
            coordinateDerivative b (fun y => G y i c) z) := by
      intro b
      have hinv : (G z)⁻¹ * G z = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne')
      have hbd : ∑ a : Fin 4, (G z)⁻¹ a b * G z a d = (1 : Matrix (Fin 4) (Fin 4) ℝ) b d := by
        have h1 := congrFun (congrFun hinv b) d
        simp only [Matrix.mul_apply] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [h.inv_symm.apply a b]
      calc ∑ a : Fin 4, (1 / 2 : ℝ) * ((G z)⁻¹ a b *
              (coordinateDerivative i (fun y => G y c b) z +
                coordinateDerivative c (fun y => G y i b) z -
                coordinateDerivative b (fun y => G y i c) z)) * G z a d
          = (1 / 2 : ℝ) * (∑ a : Fin 4, (G z)⁻¹ a b * G z a d) *
              (coordinateDerivative i (fun y => G y c b) z +
                coordinateDerivative c (fun y => G y i b) z -
                coordinateDerivative b (fun y => G y i c) z) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ = _ := by rw [hbd]
    simp_rw [hmul]
    rw [Finset.sum_eq_single d]
    · simp [Matrix.one_apply_eq]
    · intro b _ hbd; simp [Matrix.one_apply_ne hbd]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  rw [Finset.sum_add_distrib]
  have hswap : ∑ a : Fin 4, christoffel G z a i l * G z k a =
      ∑ a : Fin 4, christoffel G z a i l * G z a k := by
    refine Finset.sum_congr rfl fun a _ => by rw [h.symm.apply k a]
  rw [hswap, hsum_one k l, hsum_one l k]
  have hsym : (fun y => G y l k) =ᶠ[𝓝 z] (fun y => G y k l) := by
    filter_upwards [h.2.1] with y hy; exact hy.1.apply k l
  rw [coordDeriv_congr hsym]
  ring

private lemma christoffel_trace {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) (i : Fin 4) :
    ∑ c : Fin 4, christoffel G z c i c =
      (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
        (G z)⁻¹ a b * coordinateDerivative i (fun y => G y b a) z := by
  simp only [christoffel, ← Finset.mul_sum]
  congr 1
  have hcancel : (∑ c : Fin 4, ∑ b : Fin 4,
      (G z)⁻¹ c b * (coordinateDerivative c (fun y => G y i b) z -
        coordinateDerivative b (fun y => G y i c) z)) = 0 := by
    have hsplit : (∑ c : Fin 4, ∑ b : Fin 4,
        (G z)⁻¹ c b * (coordinateDerivative c (fun y => G y i b) z -
          coordinateDerivative b (fun y => G y i c) z)) =
        (∑ c : Fin 4, ∑ b : Fin 4, (G z)⁻¹ c b * coordinateDerivative c (fun y => G y i b) z) -
        (∑ c : Fin 4, ∑ b : Fin 4, (G z)⁻¹ c b * coordinateDerivative b (fun y => G y i c) z) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, sub_eq_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
    rw [h.inv_symm.apply b c]
  have hrew : ∀ c b : Fin 4,
      (G z)⁻¹ c b * (coordinateDerivative i (fun y => G y c b) z +
        coordinateDerivative c (fun y => G y i b) z -
        coordinateDerivative b (fun y => G y i c) z) =
      (G z)⁻¹ c b * coordinateDerivative i (fun y => G y c b) z +
      (G z)⁻¹ c b * (coordinateDerivative c (fun y => G y i b) z -
        coordinateDerivative b (fun y => G y i c) z) := fun _ _ => by ring
  simp_rw [hrew, Finset.sum_add_distrib, hcancel, add_zero]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hsym : (fun y => G y a b) =ᶠ[𝓝 z] (fun y => G y b a) := by
    filter_upwards [h.2.1] with y hy; exact hy.1.apply b a
  rw [coordDeriv_congr hsym]

private lemma curvature_antisymm_ij (G : MetricCoefficients) (z : Coordinates) (a i j k : Fin 4) :
    curvature G z a i j k = -curvature G z a j i k := by
  unfold curvature
  have hsum : (∑ b : Fin 4, (christoffel G z a i b * christoffel G z b j k -
      christoffel G z a j b * christoffel G z b i k)) =
      -(∑ b : Fin 4, (christoffel G z a j b * christoffel G z b i k -
      christoffel G z a i b * christoffel G z b j k)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hsum]; ring

private lemma curvature_first_bianchi {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) (a i j k : Fin 4) :
    curvature G z a i j k + curvature G z a j k i + curvature G z a k i j = 0 := by
  have hgsym : ∀ x y : Fin 4, (fun w => christoffel G w a x y) =ᶠ[𝓝 z]
      (fun w => christoffel G w a y x) := fun x y => by
    filter_upwards [h.eventually] with w hw; exact christoffel_symm hw a x y
  have hd1 : coordinateDerivative i (fun w => christoffel G w a j k) z =
      coordinateDerivative i (fun w => christoffel G w a k j) z := coordDeriv_congr (hgsym j k)
  have hd2 : coordinateDerivative j (fun w => christoffel G w a k i) z =
      coordinateDerivative j (fun w => christoffel G w a i k) z := coordDeriv_congr (hgsym k i)
  have hd3 : coordinateDerivative k (fun w => christoffel G w a i j) z =
      coordinateDerivative k (fun w => christoffel G w a j i) z := coordDeriv_congr (hgsym i j)
  unfold curvature
  rw [hd1, hd2, hd3]
  have hsum : ∀ b : Fin 4,
      (christoffel G z a i b * christoffel G z b j k - christoffel G z a j b * christoffel G z b i k) +
      (christoffel G z a j b * christoffel G z b k i - christoffel G z a k b * christoffel G z b j i) +
      (christoffel G z a k b * christoffel G z b i j - christoffel G z a i b * christoffel G z b k j) = 0 := by
    intro b
    rw [christoffel_symm h b k j, christoffel_symm h b k i, christoffel_symm h b j i]; ring
  have htot : (∑ b : Fin 4, (christoffel G z a i b * christoffel G z b j k - christoffel G z a j b * christoffel G z b i k)) +
      (∑ b : Fin 4, (christoffel G z a j b * christoffel G z b k i - christoffel G z a k b * christoffel G z b j i)) +
      (∑ b : Fin 4, (christoffel G z a k b * christoffel G z b i j - christoffel G z a i b * christoffel G z b k j)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun b _ => hsum b
  linarith

private lemma curvatureCovariant_antisymm_ij (G : MetricCoefficients) (z : Coordinates) (i j k l : Fin 4) :
    curvatureCovariant G z (vec4 i j k l) = -curvatureCovariant G z (vec4 j i k l) := by
  unfold curvatureCovariant
  simp only [vec4, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => by rw [curvature_antisymm_ij]; ring

private lemma curvatureCovariant_first_bianchi {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) (i j k l : Fin 4) :
    curvatureCovariant G z (vec4 i j k l) + curvatureCovariant G z (vec4 j k i l) +
      curvatureCovariant G z (vec4 k i j l) = 0 := by
  unfold curvatureCovariant
  simp only [vec4, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hb := curvature_first_bianchi h a i j k
  calc G z a l * curvature G z a i j k + G z a l * curvature G z a j k i + G z a l * curvature G z a k i j
      = G z a l * (curvature G z a i j k + curvature G z a j k i + curvature G z a k i j) := by ring
    _ = 0 := by rw [hb, mul_zero]

private lemma curvatureCovariant_antisymm_kl {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) (i j k l : Fin 4) :
    curvatureCovariant G z (vec4 i j k l) = -curvatureCovariant G z (vec4 i j l k) := by
  -- Differentiate `metric_compat` along `i` and `j` and subtract using Schwarz's theorem!
  have hmc : ∀ m : Fin 4, (fun y => coordinateDerivative m (fun w => G w k l) y) =ᶠ[𝓝 z]
      fun y => ∑ a : Fin 4, (christoffel G y a m k * G y a l + christoffel G y a m l * G y k a) := by
    intro m
    filter_upwards [h.eventually] with y hy
    exact metric_compat hy m k l
  have hcomm : coordinateDerivative i (coordinateDerivative j (fun w => G w k l)) z -
      coordinateDerivative j (coordinateDerivative i (fun w => G w k l)) z = 0 := by
    rw [coordDeriv_comm ((h.1 k l).of_le (by exact WithTop.coe_le_coe.mpr le_top))]; ring
  have hexp : ∀ m n : Fin 4,
      coordinateDerivative m (coordinateDerivative n (fun w => G w k l)) z =
      ∑ a : Fin 4, (coordinateDerivative m (fun y => christoffel G y a n k) z * G z a l +
        christoffel G z a n k * ∑ b : Fin 4, (christoffel G z b m a * G z b l + christoffel G z b m l * G z a b) +
        coordinateDerivative m (fun y => christoffel G y a n l) z * G z a k +
        christoffel G z a n l * ∑ b : Fin 4, (christoffel G z b m k * G z b a + christoffel G z b m a * G z k b)) := by
    intro m n
    rw [coordDeriv_congr (hmc n)]
    rw [coordDeriv_sum Finset.univ (fun a _ =>
      (((contDiffAt_christoffel h a n k).differentiableAt (by simp)).fun_mul ((h.1 a l).differentiableAt (by simp))).fun_add
      (((contDiffAt_christoffel h a n l).differentiableAt (by simp)).fun_mul ((h.1 k a).differentiableAt (by simp))))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [coordDeriv_add (((contDiffAt_christoffel h a n k).differentiableAt (by simp)).fun_mul ((h.1 a l).differentiableAt (by simp)))
      (((contDiffAt_christoffel h a n l).differentiableAt (by simp)).fun_mul ((h.1 k a).differentiableAt (by simp))),
      coordDeriv_mul ((contDiffAt_christoffel h a n k).differentiableAt (by simp)) ((h.1 a l).differentiableAt (by simp)),
      coordDeriv_mul ((contDiffAt_christoffel h a n l).differentiableAt (by simp)) ((h.1 k a).differentiableAt (by simp)),
      metric_compat h m a l, metric_compat h m k a, h.symm.apply k a]
    ring
  rw [hexp i j, hexp j i] at hcomm
  -- Cancel the symmetric `(Γ_{a j k} Γ_{b i l} - Γ_{a i k} Γ_{b j l}) G_{a b}` cross terms!
  have hcross : (∑ a : Fin 4, ∑ b : Fin 4,
      (christoffel G z a j k * (christoffel G z b i l * G z a b) -
       christoffel G z a i k * (christoffel G z b j l * G z a b) +
       christoffel G z a j l * (christoffel G z b i k * G z b a) -
       christoffel G z a i l * (christoffel G z b j k * G z b a))) = 0 := by
    have h1 : ∑ a : Fin 4, ∑ b : Fin 4,
        (christoffel G z a j l * (christoffel G z b i k * G z b a) -
         christoffel G z a i l * (christoffel G z b j k * G z b a)) =
        ∑ a : Fin 4, ∑ b : Fin 4,
        (christoffel G z a i k * (christoffel G z b j l * G z a b) -
         christoffel G z a j k * (christoffel G z b i l * G z a b)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    have hsplit : (∑ a : Fin 4, ∑ b : Fin 4,
        (christoffel G z a j k * (christoffel G z b i l * G z a b) -
         christoffel G z a i k * (christoffel G z b j l * G z a b) +
         christoffel G z a j l * (christoffel G z b i k * G z b a) -
         christoffel G z a i l * (christoffel G z b j k * G z b a))) =
        (∑ a : Fin 4, ∑ b : Fin 4,
          (christoffel G z a j k * (christoffel G z b i l * G z a b) -
           christoffel G z a i k * (christoffel G z b j l * G z a b))) +
        (∑ a : Fin 4, ∑ b : Fin 4,
          (christoffel G z a j l * (christoffel G z b i k * G z b a) -
           christoffel G z a i l * (christoffel G z b j k * G z b a))) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsplit, h1, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun b _ => by ring
  have hcurv_sum : curvatureCovariant G z (vec4 i j k l) + curvatureCovariant G z (vec4 i j l k) = 0 := by
    unfold curvatureCovariant curvature
    simp only [vec4]
    -- Show `hcomm` equals `curvatureCovariant (i,j,k,l) + curvatureCovariant (i,j,l,k) + hcross`!
    have hquad1 : ∀ (c d : Fin 4),
        (∑ a : Fin 4, G z a d * ∑ b : Fin 4,
          (christoffel G z a i b * christoffel G z b j c - christoffel G z a j b * christoffel G z b i c)) =
        ∑ a : Fin 4, ∑ b : Fin 4,
          (christoffel G z a j c * (christoffel G z b i a * G z b d) -
           christoffel G z a i c * (christoffel G z b j a * G z b d)) := by
      intro c d
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hquad2 : (∑ a : Fin 4, ∑ b : Fin 4,
        (christoffel G z a j l * (christoffel G z b i a * G z k b) -
         christoffel G z a i l * (christoffel G z b j a * G z k b))) =
        ∑ a : Fin 4, ∑ b : Fin 4,
        (christoffel G z a j l * (christoffel G z b i a * G z b k) -
         christoffel G z a i l * (christoffel G z b j a * G z b k)) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [h.symm.apply k b]
    have hLHS_rew :
        (∑ a : Fin 4, G z a l * (coordinateDerivative i (fun y => christoffel G y a j k) z -
            coordinateDerivative j (fun y => christoffel G y a i k) z +
            ∑ b : Fin 4, (christoffel G z a i b * christoffel G z b j k - christoffel G z a j b * christoffel G z b i k))) +
        (∑ a : Fin 4, G z a k * (coordinateDerivative i (fun y => christoffel G y a j l) z -
            coordinateDerivative j (fun y => christoffel G y a i l) z +
            ∑ b : Fin 4, (christoffel G z a i b * christoffel G z b j l - christoffel G z a j b * christoffel G z b i l))) +
        (∑ a : Fin 4, ∑ b : Fin 4,
          (christoffel G z a j k * (christoffel G z b i l * G z a b) -
           christoffel G z a i k * (christoffel G z b j l * G z a b) +
           christoffel G z a j l * (christoffel G z b i k * G z b a) -
           christoffel G z a i l * (christoffel G z b j k * G z b a))) =
        (∑ a : Fin 4, (coordinateDerivative i (fun y => christoffel G y a j k) z * G z a l +
          christoffel G z a j k * ∑ b : Fin 4, (christoffel G z b i a * G z b l + christoffel G z b i l * G z a b) +
          coordinateDerivative i (fun y => christoffel G y a j l) z * G z a k +
          christoffel G z a j l * ∑ b : Fin 4, (christoffel G z b i k * G z b a + christoffel G z b i a * G z k b))) -
        (∑ a : Fin 4, (coordinateDerivative j (fun y => christoffel G y a i k) z * G z a l +
          christoffel G z a i k * ∑ b : Fin 4, (christoffel G z b j a * G z b l + christoffel G z b j l * G z a b) +
          coordinateDerivative j (fun y => christoffel G y a i l) z * G z a k +
          christoffel G z a i l * ∑ b : Fin 4, (christoffel G z b j k * G z b a + christoffel G z b j a * G z k b))) := by
      have hL1 : (∑ a : Fin 4, G z a l * (coordinateDerivative i (fun y => christoffel G y a j k) z -
            coordinateDerivative j (fun y => christoffel G y a i k) z +
            ∑ b : Fin 4, (christoffel G z a i b * christoffel G z b j k - christoffel G z a j b * christoffel G z b i k))) =
          (∑ a : Fin 4, coordinateDerivative i (fun y => christoffel G y a j k) z * G z a l) -
          (∑ a : Fin 4, coordinateDerivative j (fun y => christoffel G y a i k) z * G z a l) +
          (∑ a : Fin 4, ∑ b : Fin 4, christoffel G z a j k * christoffel G z b i a * G z b l) -
          (∑ a : Fin 4, ∑ b : Fin 4, christoffel G z a i k * christoffel G z b j a * G z b l) := by
        simp_rw [mul_add, Finset.sum_add_distrib, hquad1 k l, mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
        have hc1 : (∑ a : Fin 4, G z a l * coordinateDerivative i (fun y => christoffel G y a j k) z) =
            ∑ a : Fin 4, coordinateDerivative i (fun y => christoffel G y a j k) z * G z a l :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        have hc2 : (∑ a : Fin 4, G z a l * coordinateDerivative j (fun y => christoffel G y a i k) z) =
            ∑ a : Fin 4, coordinateDerivative j (fun y => christoffel G y a i k) z * G z a l :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hc1, hc2]; ring
      have hL2 : (∑ a : Fin 4, G z a k * (coordinateDerivative i (fun y => christoffel G y a j l) z -
            coordinateDerivative j (fun y => christoffel G y a i l) z +
            ∑ b : Fin 4, (christoffel G z a i b * christoffel G z b j l - christoffel G z a j b * christoffel G z b i l))) =
          (∑ a : Fin 4, coordinateDerivative i (fun y => christoffel G y a j l) z * G z a k) -
          (∑ a : Fin 4, coordinateDerivative j (fun y => christoffel G y a i l) z * G z a k) +
          (∑ a : Fin 4, ∑ b : Fin 4, christoffel G z a j l * christoffel G z b i a * G z k b) -
          (∑ a : Fin 4, ∑ b : Fin 4, christoffel G z a i l * christoffel G z b j a * G z k b) := by
        simp_rw [mul_add, Finset.sum_add_distrib, hquad1 l k, ← hquad2, mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
        have hc1 : (∑ a : Fin 4, G z a k * coordinateDerivative i (fun y => christoffel G y a j l) z) =
            ∑ a : Fin 4, coordinateDerivative i (fun y => christoffel G y a j l) z * G z a k :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        have hc2 : (∑ a : Fin 4, G z a k * coordinateDerivative j (fun y => christoffel G y a i l) z) =
            ∑ a : Fin 4, coordinateDerivative j (fun y => christoffel G y a i l) z * G z a k :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hc1, hc2]; ring
      rw [hL1, hL2]
      have hR1 : (∑ a : Fin 4, (coordinateDerivative i (fun y => christoffel G y a j k) z * G z a l +
          christoffel G z a j k * ∑ b : Fin 4, (christoffel G z b i a * G z b l + christoffel G z b i l * G z a b) +
          coordinateDerivative i (fun y => christoffel G y a j l) z * G z a k +
          christoffel G z a j l * ∑ b : Fin 4, (christoffel G z b i k * G z b a + christoffel G z b i a * G z k b))) =
          (∑ a : Fin 4, coordinateDerivative i (fun y => christoffel G y a j k) z * G z a l) +
          (∑ a : Fin 4, ∑ b : Fin 4, christoffel G z a j k * christoffel G z b i a * G z b l) +
          (∑ a : Fin 4, ∑ b : Fin 4, christoffel G z a j k * christoffel G z b i l * G z a b) +
          (∑ a : Fin 4, coordinateDerivative i (fun y => christoffel G y a j l) z * G z a k) +
          (∑ a : Fin 4, ∑ b : Fin 4, christoffel G z a j l * christoffel G z b i k * G z b a) +
          (∑ a : Fin 4, ∑ b : Fin 4, christoffel G z a j l * christoffel G z b i a * G z k b) := by
        simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum, ← mul_assoc]; ring
      have hR2 : (∑ a : Fin 4, (coordinateDerivative j (fun y => christoffel G y a i k) z * G z a l +
          christoffel G z a i k * ∑ b : Fin 4, (christoffel G z b j a * G z b l + christoffel G z b j l * G z a b) +
          coordinateDerivative j (fun y => christoffel G y a i l) z * G z a k +
          christoffel G z a i l * ∑ b : Fin 4, (christoffel G z b j k * G z b a + christoffel G z b j a * G z k b))) =
          (∑ a : Fin 4, coordinateDerivative j (fun y => christoffel G y a i k) z * G z a l) +
          (∑ a : Fin 4, ∑ b : Fin 4, christoffel G z a i k * christoffel G z b j a * G z b l) +
          (∑ a : Fin 4, ∑ b : Fin 4, christoffel G z a i k * christoffel G z b j l * G z a b) +
          (∑ a : Fin 4, coordinateDerivative j (fun y => christoffel G y a i l) z * G z a k) +
          (∑ a : Fin 4, ∑ b : Fin 4, christoffel G z a i l * christoffel G z b j k * G z b a) +
          (∑ a : Fin 4, ∑ b : Fin 4, christoffel G z a i l * christoffel G z b j a * G z k b) := by
        simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum, ← mul_assoc]; ring
      have hsym_ab : ∀ (u v : Fin 4),
          (∑ a : Fin 4, ∑ b : Fin 4, christoffel G z a u k * christoffel G z b v l * G z a b) =
          ∑ a : Fin 4, ∑ b : Fin 4, christoffel G z a v l * christoffel G z b u k * G z b a := fun u v => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
          rw [h.symm.apply b a]; ring
      rw [hcross, add_zero, hR1, hR2, hsym_ab j i, hsym_ab i j]
      ring
    linarith
  linarith

private lemma curvatureCovariant_pair_symm {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) (i j k l : Fin 4) :
    curvatureCovariant G z (vec4 i j k l) = curvatureCovariant G z (vec4 k l i j) := by
  let R (a b c d : Fin 4) := curvatureCovariant G z (vec4 a b c d)
  have h1 : ∀ a b c d, R a b c d = -R b a c d := fun a b c d => curvatureCovariant_antisymm_ij G z a b c d
  have h2 : ∀ a b c d, R a b c d = -R a b d c := fun a b c d => curvatureCovariant_antisymm_kl h a b c d
  have hb : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0 := fun a b c d => curvatureCovariant_first_bianchi h a b c d
  have e1 := hb i j k l
  have e2 := hb j k l i
  have e3 := hb k l i j
  have e4 := hb l i j k
  -- Canonicalize via `h1` and `h2`:
  have c1 : R j k l i = -R j k i l := h2 j k l i
  have c2 : R k l j i = -R k l i j := h2 k l j i
  have c3 : R l j k i = R j l i k := by rw [h1 l j k i, h2 j l k i]; ring
  have c4 : R l i k j = -R l i j k := h2 l i k j
  have c5 : R i k l j = R k i j l := by rw [h1 i k l j, h2 k i l j]; ring
  have c6 : R i j l k = -R i j k l := h2 i j l k
  have c7 : R j l i k = R j l i k := rfl
  change R i j k l = R k l i j
  linarith

end LocalRiemannianGeometry

-- Part B3: Second Bianchi, general-metric Pfaffian = Gauss-Bonnet, Einstein simplification,
-- general-metric Berger bound, and chart pullback laws.

section CurvatureInvariants

private def ricciTensor (G : MetricCoefficients) (z : Coordinates) (j k : Fin 4) : ℝ :=
  ∑ a : Fin 4, curvature G z a a j k

private def ricciNormSq (G : MetricCoefficients) (z : Coordinates) : ℝ :=
  ∑ j : Fin 4, ∑ k : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
    (G z)⁻¹ j a * (G z)⁻¹ k b * ricciTensor G z j k * ricciTensor G z a b

private def scalarCurv (G : MetricCoefficients) (z : Coordinates) : ℝ :=
  ∑ j : Fin 4, ∑ k : Fin 4, (G z)⁻¹ j k * ricciTensor G z j k

private def gaussBonnetDensity (G : MetricCoefficients) (z : Coordinates) : ℝ :=
  curvatureNormSq G z - 4 * ricciNormSq G z + (scalarCurv G z)^2

/-- Covariant derivative of the `(1,3)` curvature tensor `R^a_{ijk}`. -/
private def covDerivCurv (G : MetricCoefficients) (z : Coordinates) (m a i j k : Fin 4) : ℝ :=
  coordinateDerivative m (fun y => curvature G y a i j k) z
    + ∑ q : Fin 4, christoffel G z a m q * curvature G z q i j k
    - ∑ q : Fin 4, christoffel G z q m i * curvature G z a q j k
    - ∑ q : Fin 4, christoffel G z q m j * curvature G z a i q k
    - ∑ q : Fin 4, christoffel G z q m k * curvature G z a i j q

/-- Covariant derivative of the covariant curvature tensor `R_{ijkl}`. -/
private def covDerivR (G : MetricCoefficients) (z : Coordinates) (m i j k l : Fin 4) : ℝ :=
  coordinateDerivative m (fun y => curvatureCovariant G y (vec4 i j k l)) z
    - ∑ q : Fin 4, christoffel G z q m i * curvatureCovariant G z (vec4 q j k l)
    - ∑ q : Fin 4, christoffel G z q m j * curvatureCovariant G z (vec4 i q k l)
    - ∑ q : Fin 4, christoffel G z q m k * curvatureCovariant G z (vec4 i j q l)
    - ∑ q : Fin 4, christoffel G z q m l * curvatureCovariant G z (vec4 i j k q)

private lemma covDerivR_eq_sum_covDerivCurv {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) (m i j k l : Fin 4) :
    covDerivR G z m i j k l = ∑ a : Fin 4, G z a l * covDerivCurv G z m a i j k := by
  unfold covDerivR covDerivCurv curvatureCovariant
  simp only [vec4]
  rw [coordDeriv_sum Finset.univ (fun a _ =>
    ((h.1 a l).differentiableAt (by simp)).fun_mul ((contDiffAt_curvature h a i j k).differentiableAt (by simp)))]
  have hterm : ∀ a : Fin 4,
      coordinateDerivative m (fun y => G y a l * curvature G y a i j k) z =
      G z a l * coordinateDerivative m (fun y => curvature G y a i j k) z +
      (∑ q : Fin 4, (christoffel G z q m a * G z q l + christoffel G z q m l * G z a q)) *
        curvature G z a i j k := by
    intro a
    rw [coordDeriv_mul ((h.1 a l).differentiableAt (by simp))
      ((contDiffAt_curvature h a i j k).differentiableAt (by simp)), metric_compat h m a l]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have hsmul : (∑ a : Fin 4, (∑ q : Fin 4, (christoffel G z q m a * G z q l + christoffel G z q m l * G z a q)) * curvature G z a i j k) =
      ∑ a : Fin 4, ∑ q : Fin 4, (christoffel G z q m a * G z q l + christoffel G z q m l * G z a q) * curvature G z a i j k :=
    Finset.sum_congr rfl fun a _ => Finset.sum_mul ..
  rw [hsmul]
  have hswap1 : (∑ a : Fin 4, ∑ q : Fin 4, christoffel G z q m a * G z q l * curvature G z a i j k) =
      ∑ a : Fin 4, G z a l * ∑ q : Fin 4, christoffel G z a m q * curvature G z q i j k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
  have hswap2 : (∑ a : Fin 4, ∑ q : Fin 4, christoffel G z q m l * G z a q * curvature G z a i j k) =
      ∑ q : Fin 4, christoffel G z q m l * ∑ a : Fin 4, G z a q * curvature G z a i j k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  have hswap_c : ∀ (f : Fin 4 → Fin 4 → ℝ),
      (∑ q : Fin 4, christoffel G z q m i * ∑ a : Fin 4, G z a l * f a q) =
      ∑ a : Fin 4, G z a l * ∑ q : Fin 4, christoffel G z q m i * f a q := by
    intro f
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => by ring
  have hswap_j : ∀ (f : Fin 4 → Fin 4 → ℝ),
      (∑ q : Fin 4, christoffel G z q m j * ∑ a : Fin 4, G z a l * f a q) =
      ∑ a : Fin 4, G z a l * ∑ q : Fin 4, christoffel G z q m j * f a q := by
    intro f
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => by ring
  have hswap_k : ∀ (f : Fin 4 → Fin 4 → ℝ),
      (∑ q : Fin 4, christoffel G z q m k * ∑ a : Fin 4, G z a l * f a q) =
      ∑ a : Fin 4, G z a l * ∑ q : Fin 4, christoffel G z q m k * f a q := by
    intro f
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => by ring
  have hsplit_add : (∑ a : Fin 4, ∑ q : Fin 4,
      (christoffel G z q m a * G z q l + christoffel G z q m l * G z a q) * curvature G z a i j k) =
      (∑ a : Fin 4, ∑ q : Fin 4, christoffel G z q m a * G z q l * curvature G z a i j k) +
      (∑ a : Fin 4, ∑ q : Fin 4, christoffel G z q m l * G z a q * curvature G z a i j k) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hsplit_add, hswap1, hswap2,
      hswap_c (fun a q => curvature G z a q j k),
      hswap_j (fun a q => curvature G z a i q k),
      hswap_k (fun a q => curvature G z a i j q)]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Second Bianchi identity for the `(1,3)` curvature tensor. -/
private lemma curvature_second_bianchi_13 {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) (m a i j k : Fin 4) :
    covDerivCurv G z m a i j k + covDerivCurv G z i a j m k + covDerivCurv G z j a m i k = 0 := by
  -- Expand `∂_m R^a_{ijk}` directly; use `coordDeriv_comm` and `christoffel_symm`!
  let Γ (p q r : Fin 4) := christoffel G z p q r
  let dΓ (u p q r : Fin 4) := coordinateDerivative u (fun y => christoffel G y p q r) z
  let ddΓ (u v p q r : Fin 4) := coordinateDerivative u (fun y => coordinateDerivative v (fun w => christoffel G w p q r) y) z
  have hdd : ∀ u v p q r, ddΓ u v p q r = ddΓ v u p q r := fun u v p q r =>
    coordDeriv_comm ((contDiffAt_christoffel h p q r).of_le (by exact WithTop.coe_le_coe.mpr le_top))
  have hΓsym : ∀ p q r, Γ p q r = Γ p r q := fun p q r => christoffel_symm h p q r
  have hdR : ∀ u v w : Fin 4,
      coordinateDerivative u (fun y => curvature G y a v w k) z =
      ddΓ u v a w k - ddΓ u w a v k +
      ∑ b : Fin 4, (dΓ u a v b * Γ b w k + Γ a v b * dΓ u b w k -
        dΓ u a w b * Γ b v k - Γ a w b * dΓ u b v k) := by
    intro u v w
    unfold curvature
    rw [coordDeriv_add (((contDiffAt_coordDeriv_infty (contDiffAt_christoffel h a w k) v).differentiableAt (by simp)).fun_sub
        ((contDiffAt_coordDeriv_infty (contDiffAt_christoffel h a v k) w).differentiableAt (by simp)))
        (DifferentiableAt.fun_sum fun b _ =>
          (((contDiffAt_christoffel h a v b).differentiableAt (by simp)).fun_mul ((contDiffAt_christoffel h b w k).differentiableAt (by simp))).fun_sub
          (((contDiffAt_christoffel h a w b).differentiableAt (by simp)).fun_mul ((contDiffAt_christoffel h b v k).differentiableAt (by simp)))),
      coordDeriv_sub ((contDiffAt_coordDeriv_infty (contDiffAt_christoffel h a w k) v).differentiableAt (by simp))
        ((contDiffAt_coordDeriv_infty (contDiffAt_christoffel h a v k) w).differentiableAt (by simp)),
      coordDeriv_sum Finset.univ (fun b _ =>
        (((contDiffAt_christoffel h a v b).differentiableAt (by simp)).fun_mul ((contDiffAt_christoffel h b w k).differentiableAt (by simp))).fun_sub
        (((contDiffAt_christoffel h a w b).differentiableAt (by simp)).fun_mul ((contDiffAt_christoffel h b v k).differentiableAt (by simp))))]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [coordDeriv_sub (((contDiffAt_christoffel h a v b).differentiableAt (by simp)).fun_mul ((contDiffAt_christoffel h b w k).differentiableAt (by simp)))
      (((contDiffAt_christoffel h a w b).differentiableAt (by simp)).fun_mul ((contDiffAt_christoffel h b v k).differentiableAt (by simp))),
      coordDeriv_mul ((contDiffAt_christoffel h a v b).differentiableAt (by simp)) ((contDiffAt_christoffel h b w k).differentiableAt (by simp)),
      coordDeriv_mul ((contDiffAt_christoffel h a w b).differentiableAt (by simp)) ((contDiffAt_christoffel h b v k).differentiableAt (by simp))]
    dsimp only [Γ, dΓ]
    ring
  -- Notice the `- ∑ q, Γ q m i * R a q j k - ∑ q, Γ q m j * R a i q k` terms cancel in the cyclic sum!
  have hmid :
      (-∑ q : Fin 4, Γ q m i * curvature G z a q j k - ∑ q : Fin 4, Γ q m j * curvature G z a i q k) +
      (-∑ q : Fin 4, Γ q i j * curvature G z a q m k - ∑ q : Fin 4, Γ q i m * curvature G z a j q k) +
      (-∑ q : Fin 4, Γ q j m * curvature G z a q i k - ∑ q : Fin 4, Γ q j i * curvature G z a m q k) = 0 := by
    have ha1 : ∀ q, curvature G z a j q k = -curvature G z a q j k := fun q => curvature_antisymm_ij G z a j q k
    have ha2 : ∀ q, curvature G z a m q k = -curvature G z a q m k := fun q => curvature_antisymm_ij G z a m q k
    have ha3 : ∀ q, curvature G z a i q k = -curvature G z a q i k := fun q => curvature_antisymm_ij G z a i q k
    simp_rw [ha1, ha2, ha3, hΓsym _ i m, hΓsym _ j i, hΓsym _ m j]
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    ring
  -- Now expand the remaining terms `∂_u R + Γ^a_{uq} R^q - Γ^q_{uk} R^a_q`!
  have hrem :
      (coordinateDerivative m (fun y => curvature G y a i j k) z +
        ∑ q : Fin 4, Γ a m q * curvature G z q i j k - ∑ q : Fin 4, Γ q m k * curvature G z a i j q) +
      (coordinateDerivative i (fun y => curvature G y a j m k) z +
        ∑ q : Fin 4, Γ a i q * curvature G z q j m k - ∑ q : Fin 4, Γ q i k * curvature G z a j m q) +
      (coordinateDerivative j (fun y => curvature G y a m i k) z +
        ∑ q : Fin 4, Γ a j q * curvature G z q m i k - ∑ q : Fin 4, Γ q j k * curvature G z a m i q) = 0 := by
    rw [hdR m i j, hdR i j m, hdR j m i]
    have hdd_sum : (ddΓ m i a j k - ddΓ m j a i k) + (ddΓ i j a m k - ddΓ i m a j k) +
        (ddΓ j m a i k - ddΓ j i a m k) = 0 := by
      rw [hdd i m a j k, hdd j m a i k, hdd j i a m k]; ring
    -- Expand `curvature` in the `Γ * R` terms into `Γ * dΓ` + `Γ * Γ * Γ`:
    have hGR : ∀ u v w : Fin 4,
        (∑ q : Fin 4, Γ a u q * curvature G z q v w k) - (∑ q : Fin 4, Γ q u k * curvature G z a v w q) =
        (∑ q : Fin 4, (Γ a u q * (dΓ v q w k - dΓ w q v k) - Γ q u k * (dΓ v a w q - dΓ w a v q))) +
        (∑ q : Fin 4, ∑ b : Fin 4,
          (Γ a u q * (Γ q v b * Γ b w k - Γ q w b * Γ b v k) -
           Γ q u k * (Γ a v b * Γ b w q - Γ a w b * Γ b v q))) := by
      intro u v w
      unfold curvature
      simp only [Γ, dΓ, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have h1 : (∑ q : Fin 4, christoffel G z a u q * (coordinateDerivative v (fun y => christoffel G y q w k) z -
            coordinateDerivative w (fun y => christoffel G y q v k) z)) -
          (∑ q : Fin 4, christoffel G z q u k * (coordinateDerivative v (fun y => christoffel G y a w q) z -
            coordinateDerivative w (fun y => christoffel G y a v q) z)) =
          ∑ q : Fin 4, (christoffel G z a u q * (coordinateDerivative v (fun y => christoffel G y q w k) z -
            coordinateDerivative w (fun y => christoffel G y q v k) z) -
            christoffel G z q u k * (coordinateDerivative v (fun y => christoffel G y a w q) z -
            coordinateDerivative w (fun y => christoffel G y a v q) z)) := by rw [Finset.sum_sub_distrib]
      have h2 : (∑ q : Fin 4, ∑ b : Fin 4, christoffel G z a u q *
            (christoffel G z q v b * christoffel G z b w k - christoffel G z q w b * christoffel G z b v k)) -
          (∑ q : Fin 4, ∑ b : Fin 4, christoffel G z q u k *
            (christoffel G z a v b * christoffel G z b w q - christoffel G z a w b * christoffel G z b v q)) =
          ∑ q : Fin 4, ∑ b : Fin 4, (christoffel G z a u q *
            (christoffel G z q v b * christoffel G z b w k - christoffel G z q w b * christoffel G z b v k) -
            christoffel G z q u k *
            (christoffel G z a v b * christoffel G z b w q - christoffel G z a w b * christoffel G z b v q)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_sub_distrib]
      linarith
    have hGR1 := hGR m i j
    have hGR2 := hGR i j m
    have hGR3 := hGR j m i
    -- The `dΓ * Γ` single sums cancel!
    have h1sum :
        (∑ b : Fin 4, (dΓ m a i b * Γ b j k + Γ a i b * dΓ m b j k - dΓ m a j b * Γ b i k - Γ a j b * dΓ m b i k)) +
        (∑ q : Fin 4, (Γ a m q * (dΓ i q j k - dΓ j q i k) - Γ q m k * (dΓ i a j q - dΓ j a i q))) +
        (∑ b : Fin 4, (dΓ i a j b * Γ b m k + Γ a j b * dΓ i b m k - dΓ i a m b * Γ b j k - Γ a m b * dΓ i b j k)) +
        (∑ q : Fin 4, (Γ a i q * (dΓ j q m k - dΓ m q j k) - Γ q i k * (dΓ j a m q - dΓ m a j q))) +
        (∑ b : Fin 4, (dΓ j a m b * Γ b i k + Γ a m b * dΓ j b i k - dΓ j a i b * Γ b m k - Γ a i b * dΓ j b m k)) +
        (∑ q : Fin 4, (Γ a j q * (dΓ m q i k - dΓ i q m k) - Γ q j k * (dΓ m a i q - dΓ i a m q))) = 0 := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun b _ => by ring
    -- The `Γ * Γ * Γ` double sums cancel after swapping `(q ↔ b)` in the negative half!
    have h2sum_gen : ∀ (C : Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ q : Fin 4, ∑ b : Fin 4, (C a m q * (C q i b * C b j k - C q j b * C b i k) - C q m k * (C a i b * C b j q - C a j b * C b i q))) +
        (∑ q : Fin 4, ∑ b : Fin 4, (C a i q * (C q j b * C b m k - C q m b * C b j k) - C q i k * (C a j b * C b m q - C a m b * C b j q))) +
        (∑ q : Fin 4, ∑ b : Fin 4, (C a j q * (C q m b * C b i k - C q i b * C b m k) - C q j k * (C a m b * C b i q - C a i b * C b m q))) = 0 := by
      intro C
      have hsplit : ∀ (u v w : Fin 4),
          (∑ q : Fin 4, ∑ b : Fin 4, (C a u q * (C q v b * C b w k - C q w b * C b v k) - C q u k * (C a v b * C b w q - C a w b * C b v q))) =
          (∑ q : Fin 4, ∑ b : Fin 4, (C a u q * C q v b * C b w k - C a u q * C q w b * C b v k)) -
          (∑ q : Fin 4, ∑ b : Fin 4, (C a v q * C q w b * C b u k - C a w q * C q v b * C b u k)) := by
        intro u v w
        have hsub : (∑ q : Fin 4, ∑ b : Fin 4, (C a u q * (C q v b * C b w k - C q w b * C b v k) - C q u k * (C a v b * C b w q - C a w b * C b v q))) =
            (∑ q : Fin 4, ∑ b : Fin 4, (C a u q * C q v b * C b w k - C a u q * C q w b * C b v k)) -
            (∑ q : Fin 4, ∑ b : Fin 4, (C q u k * C a v b * C b w q - C q u k * C a w b * C b v q)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [hsub]; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hsplit m i j, hsplit i j m, hsplit j m i]
      have htot : ∀ (f₁ f₂ f₃ g₁ g₂ g₃ : Fin 4 → Fin 4 → ℝ),
          (∀ q b, (f₁ q b - g₁ q b) + (f₂ q b - g₂ q b) + (f₃ q b - g₃ q b) = 0) →
          ((∑ q, ∑ b, f₁ q b) - (∑ q, ∑ b, g₁ q b)) + ((∑ q, ∑ b, f₂ q b) - (∑ q, ∑ b, g₂ q b)) +
            ((∑ q, ∑ b, f₃ q b) - (∑ q, ∑ b, g₃ q b)) = 0 := by
        intro f₁ f₂ f₃ g₁ g₂ g₃ h0
        simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun b _ => h0 q b
      exact htot _ _ _ _ _ _ fun q b => by ring
    have h2sum := h2sum_gen Γ
    linarith [hGR1, hGR2, hGR3, hdd_sum, h1sum, h2sum]
  unfold covDerivCurv
  dsimp only [Γ] at hmid hrem
  linarith

private lemma curvature_second_bianchi {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) (m i j k l : Fin 4) :
    covDerivR G z m i j k l + covDerivR G z i j m k l + covDerivR G z j m i k l = 0 := by
  rw [covDerivR_eq_sum_covDerivCurv h m i j k l,
      covDerivR_eq_sum_covDerivCurv h i j m k l,
      covDerivR_eq_sum_covDerivCurv h j m i k l,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hb := curvature_second_bianchi_13 h m a i j k
  calc G z a l * covDerivCurv G z m a i j k + G z a l * covDerivCurv G z i a j m k +
        G z a l * covDerivCurv G z j a m i k
      = G z a l * (covDerivCurv G z m a i j k + covDerivCurv G z i a j m k +
          covDerivCurv G z j a m i k) := by ring
    _ = 0 := by rw [hb, mul_zero]


private lemma pfaffianSum_pullback (A : Matrix (Fin 4) (Fin 4) ℝ)
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    pfaffianSum (fun i j k l =>
      ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
        A p i * A q j * A r k * A s l * R p q r s) =
      (A.det)^2 * pfaffianSum R := by
  let R' (i j k l : Fin 4) : ℝ :=
    ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
      A p i * A q j * A r k * A s l * R p q r s
  have hstep1 : ∀ σ : Equiv.Perm (Fin 4),
      (∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ : ℝ) *
        R' (σ 0) (σ 1) (τ 0) (τ 1) * R' (σ 2) (σ 3) (τ 2) (τ 3)) =
      A.det * ∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ : ℝ) *
        ((∑ p : Fin 4, ∑ q : Fin 4, A p (σ 0) * A q (σ 1) * R p q (τ 0) (τ 1)) *
         (∑ p : Fin 4, ∑ q : Fin 4, A p (σ 2) * A q (σ 3) * R p q (τ 2) (τ 3))) := by
    intro σ
    let T (a b c d : Fin 4) : ℝ :=
      (∑ p : Fin 4, ∑ q : Fin 4, A p (σ 0) * A q (σ 1) * R p q a b) *
      (∑ p : Fin 4, ∑ q : Fin 4, A p (σ 2) * A q (σ 3) * R p q c d)
    change _ = A.det * permSum4 T
    rw [← permSum4_linear_pullback A T]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [mul_assoc]; congr 1
    have hfactor : ∀ u v x y : Fin 4,
        R' u v x y = ∑ a : Fin 4, ∑ b : Fin 4, A a x * A b y *
          (∑ p : Fin 4, ∑ q : Fin 4, A p u * A q v * R p q a b) := by
      intro u v x y
      simp only [R', Finset.mul_sum]
      let sw : (Fin 4 → Fin 4) ≃ (Fin 4 → Fin 4) :=
        { toFun := fun I => vec4 (I 2) (I 3) (I 0) (I 1)
          invFun := fun I => vec4 (I 2) (I 3) (I 0) (I 1)
          left_inv := fun I => by ext k; fin_cases k <;> rfl
          right_inv := fun I => by ext k; fin_cases k <;> rfl }
      rw [← sum_fin4_fun (fun p q a b => A p u * A q v * A a x * A b y * R p q a b),
          ← sum_fin4_fun (fun a b p q => A a x * A b y * (A p u * A q v * R p q a b))]
      refine Fintype.sum_equiv sw _ _ fun I => ?_
      change A (I 0) u * A (I 1) v * A (I 2) x * A (I 3) y * R (I 0) (I 1) (I 2) (I 3) =
        A (I 2) x * A (I 3) y * (A (I 0) u * A (I 1) v * R (I 0) (I 1) (I 2) (I 3))
      ring
    rw [hfactor (σ 0) (σ 1) (τ 0) (τ 1), hfactor (σ 2) (σ 3) (τ 2) (τ 3)]
    dsimp only [T]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
  unfold pfaffianSum
  change (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
        R' (σ 0) (σ 1) (τ 0) (τ 1) * R' (σ 2) (σ 3) (τ 2) (τ 3)) = _
  have hpull1 : (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
        R' (σ 0) (σ 1) (τ 0) (τ 1) * R' (σ 2) (σ 3) (τ 2) (τ 3)) =
      A.det * ∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ : ℝ) *
        ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
          ((∑ p : Fin 4, ∑ q : Fin 4, A p (σ 0) * A q (σ 1) * R p q (τ 0) (τ 1)) *
           (∑ p : Fin 4, ∑ q : Fin 4, A p (σ 2) * A q (σ 3) * R p q (τ 2) (τ 3))) := by
    have ha : ∀ σ : Equiv.Perm (Fin 4),
        (∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
          R' (σ 0) (σ 1) (τ 0) (τ 1) * R' (σ 2) (σ 3) (τ 2) (τ 3)) =
        (Equiv.Perm.sign σ : ℝ) * ∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ : ℝ) *
          R' (σ 0) (σ 1) (τ 0) (τ 1) * R' (σ 2) (σ 3) (τ 2) (τ 3) := fun σ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => by ring
    simp_rw [ha, hstep1]
    rw [Finset.mul_sum]
    have hsw : ∀ σ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign σ : ℝ) * (A.det * ∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ : ℝ) *
          ((∑ p : Fin 4, ∑ q : Fin 4, A p (σ 0) * A q (σ 1) * R p q (τ 0) (τ 1)) *
           (∑ p : Fin 4, ∑ q : Fin 4, A p (σ 2) * A q (σ 3) * R p q (τ 2) (τ 3)))) =
        ∑ τ : Equiv.Perm (Fin 4), A.det * ((Equiv.Perm.sign τ : ℝ) * ((Equiv.Perm.sign σ : ℝ) *
          ((∑ p : Fin 4, ∑ q : Fin 4, A p (σ 0) * A q (σ 1) * R p q (τ 0) (τ 1)) *
           (∑ p : Fin 4, ∑ q : Fin 4, A p (σ 2) * A q (σ 3) * R p q (τ 2) (τ 3))))) := fun σ => by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => by ring
    simp_rw [hsw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => by rw [Finset.mul_sum, Finset.mul_sum]
  rw [hpull1]
  have hstep2 : ∀ τ : Equiv.Perm (Fin 4),
      (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
        ((∑ p : Fin 4, ∑ q : Fin 4, A p (σ 0) * A q (σ 1) * R p q (τ 0) (τ 1)) *
         (∑ p : Fin 4, ∑ q : Fin 4, A p (σ 2) * A q (σ 3) * R p q (τ 2) (τ 3)))) =
      A.det * permSum4 (fun a b c d => R a b (τ 0) (τ 1) * R c d (τ 2) (τ 3)) := by
    intro τ
    rw [← permSum4_linear_pullback A (fun a b c d => R a b (τ 0) (τ 1) * R c d (τ 2) (τ 3))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
  simp_rw [hstep2]
  unfold permSum4
  rw [sq, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  have hsw : ∀ τ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign τ : ℝ) * (A.det * ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
        (R (σ 0) (σ 1) (τ 0) (τ 1) * R (σ 2) (σ 3) (τ 2) (τ 3))) =
      ∑ σ : Equiv.Perm (Fin 4), A.det * ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
        R (σ 0) (σ 1) (τ 0) (τ 1) * R (σ 2) (σ 3) (τ 2) (τ 3)) := fun τ => by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
  simp_rw [hsw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum]

/-- General positive-definite metric Pfaffian identity:
    `pfaffianSum R = 4 * gaussBonnetDensity G z * (G z).det`. -/
private lemma pfaffianSum_eq_gaussBonnet {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) :
    pfaffianSum (fun i j k l => curvatureCovariant G z (vec4 i j k l)) =
      4 * gaussBonnetDensity G z * (G z).det := by
  rcases posDef_exists_factor h.2.2 with ⟨M, hM, hG_eq⟩
  have hM_ne : M.det ≠ 0 := isUnit_iff_ne_zero.mp hM
  have hM_inv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
  have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  have hGinv : (G z)⁻¹ = M⁻¹ * (M⁻¹)ᵀ := by
    have hmul : (M⁻¹ * (M⁻¹)ᵀ) * G z = 1 := by
      rw [hG_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (M⁻¹)ᵀ, ← Matrix.transpose_mul,
        hM_mul_inv, Matrix.transpose_one, Matrix.one_mul, hM_inv_mul]
    exact Matrix.inv_eq_left_inv hmul
  let R (i j k l : Fin 4) : ℝ := curvatureCovariant G z (vec4 i j k l)
  let R' (i j k l : Fin 4) : ℝ :=
    ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
      M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l * R p q r s
  have hR1 : ∀ i j k l, R i j k l = -R j i k l := fun i j k l => curvatureCovariant_antisymm_ij G z i j k l
  have hR2 : ∀ i j k l, R i j k l = -R i j l k := fun i j k l => curvatureCovariant_antisymm_kl h i j k l
  have hR3 : ∀ i j k l, R i j k l = R k l i j := fun i j k l => curvatureCovariant_pair_symm h i j k l
  have hR'1 : ∀ i j k l, R' i j k l = -R' j i k l := by
    intro i j k l
    simp only [R', ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hR1 q p r s]; ring
  have hR'2 : ∀ i j k l, R' i j k l = -R' i j l k := by
    intro i j k l
    simp only [R', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    rw [hR2 p q s r]; ring
  have hR'3 : ∀ i j k l, R' i j k l = R' k l i j := by
    intro i j k l
    simp only [R']
    let sw : (Fin 4 → Fin 4) ≃ (Fin 4 → Fin 4) :=
      { toFun := fun I => vec4 (I 2) (I 3) (I 0) (I 1)
        invFun := fun I => vec4 (I 2) (I 3) (I 0) (I 1)
        left_inv := fun I => by ext u; fin_cases u <;> rfl
        right_inv := fun I => by ext u; fin_cases u <;> rfl }
    rw [← sum_fin4_fun (fun p q r s => M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l * R p q r s),
        ← sum_fin4_fun (fun p q r s => M⁻¹ p k * M⁻¹ q l * M⁻¹ r i * M⁻¹ s j * R p q r s)]
    refine Fintype.sum_equiv sw _ _ fun I => ?_
    change M⁻¹ (I 0) i * M⁻¹ (I 1) j * M⁻¹ (I 2) k * M⁻¹ (I 3) l * R (I 0) (I 1) (I 2) (I 3) =
      M⁻¹ (I 2) k * M⁻¹ (I 3) l * M⁻¹ (I 0) i * M⁻¹ (I 1) j * R (I 2) (I 3) (I 0) (I 1)
    rw [hR3 (I 0) (I 1) (I 2) (I 3)]; ring
  have hpf_pull : pfaffianSum R' = (M⁻¹.det)^2 * pfaffianSum R := pfaffianSum_pullback M⁻¹ R
  -- Now equate the three invariants `curvatureNormSq`, `ricciNormSq`, `scalarCurv` with `R'`!
  have hGinv_ent : ∀ i j : Fin 4, (G z)⁻¹ i j = ∑ a : Fin 4, M⁻¹ i a * M⁻¹ j a := by
    intro i j
    have h1 := congrFun (congrFun hGinv i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using h1
  have hnorm_eq : curvatureNormSq G z =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, (R' i j k l)^2 := by
    have hRHS : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, (R' i j k l)^2) =
        ∑ I : Fin 4 → Fin 4, ∑ J : Fin 4 → Fin 4,
          (∏ m : Fin 4, ∑ a : Fin 4, M⁻¹ (I m) a * M⁻¹ (J m) a) *
            curvatureCovariant G z I * curvatureCovariant G z J := by
      have hsq : ∀ i j k l : Fin 4, (R' i j k l)^2 =
          ∑ I : Fin 4 → Fin 4, ∑ J : Fin 4 → Fin 4,
            (∏ m : Fin 4, M⁻¹ (I m) (vec4 i j k l m) * M⁻¹ (J m) (vec4 i j k l m)) *
              curvatureCovariant G z I * curvatureCovariant G z J := by
        intro i j k l
        have hR'I : R' i j k l = ∑ I : Fin 4 → Fin 4, (∏ m : Fin 4, M⁻¹ (I m) (vec4 i j k l m)) *
            curvatureCovariant G z I := by
          have hvec : ∀ I : Fin 4 → Fin 4, vec4 (I 0) (I 1) (I 2) (I 3) = I := fun I => by
            ext m; fin_cases m <;> rfl
          have hrew : (∑ I : Fin 4 → Fin 4, (∏ m : Fin 4, M⁻¹ (I m) (vec4 i j k l m)) * curvatureCovariant G z I) =
              ∑ I : Fin 4 → Fin 4, (M⁻¹ (I 0) i * M⁻¹ (I 1) j * M⁻¹ (I 2) k * M⁻¹ (I 3) l) *
                curvatureCovariant G z (vec4 (I 0) (I 1) (I 2) (I 3)) := by
            refine Finset.sum_congr rfl fun I _ => by rw [Fin.prod_univ_four, hvec I]; simp [vec4]
          rw [hrew, sum_fin4_fun (fun p q r s => M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l * curvatureCovariant G z (vec4 p q r s))]
        rw [sq, hR'I, Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.prod_mul_distrib]; ring
      simp_rw [hsq]
      rw [← sum_fin4_fun (fun i j k l => ∑ I : Fin 4 → Fin 4, ∑ J : Fin 4 → Fin 4,
          (∏ m : Fin 4, M⁻¹ (I m) (vec4 i j k l m) * M⁻¹ (J m) (vec4 i j k l m)) *
            curvatureCovariant G z I * curvatureCovariant G z J)]
      have hvec_id : ∀ K : Fin 4 → Fin 4, vec4 (K 0) (K 1) (K 2) (K 3) = K := fun K => by
        ext m; fin_cases m <;> rfl
      simp_rw [hvec_id]
      rw [Finset.sum_comm]
      have hsw2 : ∀ I : Fin 4 → Fin 4,
          (∑ K : Fin 4 → Fin 4, ∑ J : Fin 4 → Fin 4,
            (∏ m : Fin 4, M⁻¹ (I m) (K m) * M⁻¹ (J m) (K m)) *
              curvatureCovariant G z I * curvatureCovariant G z J) =
          ∑ J : Fin 4 → Fin 4, ∑ K : Fin 4 → Fin 4,
            (∏ m : Fin 4, M⁻¹ (I m) (K m) * M⁻¹ (J m) (K m)) *
              curvatureCovariant G z I * curvatureCovariant G z J := fun _ => Finset.sum_comm
      simp_rw [hsw2]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      rw [Fintype.prod_sum]
    rw [hRHS]
    unfold curvatureNormSq
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    simp_rw [hGinv_ent]
  -- Relate `∑ a, R' a j k a` to `ricciTensor G z`:
  have hRic'_eq : ∀ j k : Fin 4,
      (∑ a : Fin 4, R' a j k a) = ∑ q : Fin 4, ∑ r : Fin 4, M⁻¹ q j * M⁻¹ r k * ricciTensor G z q r := by
    intro j k
    have hR_to_curv : ∀ p q r s : Fin 4, ∑ a : Fin 4, M⁻¹ p a * M⁻¹ s a * R p q r s =
        (G z)⁻¹ p s * R p q r s := fun p q r s => by rw [← Finset.sum_mul, hGinv_ent]
    have hstep : (∑ a : Fin 4, R' a j k a) =
        ∑ q : Fin 4, ∑ r : Fin 4, M⁻¹ q j * M⁻¹ r k *
          (∑ p : Fin 4, ∑ s : Fin 4, (G z)⁻¹ p s * R p q r s) := by
      simp only [R']
      -- Move `a` inside `p, q, r, s`:
      calc (∑ a : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
              M⁻¹ p a * M⁻¹ q j * M⁻¹ r k * M⁻¹ s a * R p q r s)
          = ∑ q : Fin 4, ∑ r : Fin 4, ∑ p : Fin 4, ∑ s : Fin 4, ∑ a : Fin 4,
              M⁻¹ p a * M⁻¹ q j * M⁻¹ r k * M⁻¹ s a * R p q r s := by
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hGinv_ent p s, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
    rw [hstep]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
    congr 1
    -- Show `∑ p s, (G z)⁻¹ p s * R p q r s = ricciTensor G z q r`!
    unfold ricciTensor
    simp only [R, curvatureCovariant, vec4, Finset.mul_sum]
    have hswap : (∑ p : Fin 4, ∑ s : Fin 4, ∑ a : Fin 4, (G z)⁻¹ p s * (G z a s * curvature G z a p q r)) =
        ∑ p : Fin 4, ∑ a : Fin 4, (∑ s : Fin 4, (G z)⁻¹ p s * G z s a) * curvature G z a p q r := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by rw [h.symm.apply a s]; ring
    rw [hswap]
    have hinv : (G z)⁻¹ * G z = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne')
    have hdel : ∀ p a : Fin 4, (∑ s : Fin 4, (G z)⁻¹ p s * G z s a) = (1 : Matrix (Fin 4) (Fin 4) ℝ) p a :=
      fun p a => by simpa [Matrix.mul_apply] using congrFun (congrFun hinv p) a
    simp_rw [hdel]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · simp [Matrix.one_apply_eq]
    · intro a _ hap; simp [Matrix.one_apply_ne (Ne.symm hap)]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hric_eq : ricciNormSq G z = ∑ j : Fin 4, ∑ k : Fin 4, (∑ a : Fin 4, R' a j k a)^2 := by
    simp_rw [hRic'_eq, sq]
    unfold ricciNormSq
    have h1' : (∑ j : Fin 4, ∑ k : Fin 4,
        (∑ q : Fin 4, ∑ r : Fin 4, M⁻¹ q j * M⁻¹ r k * ricciTensor G z q r) *
        (∑ a : Fin 4, ∑ b : Fin 4, M⁻¹ a j * M⁻¹ b k * ricciTensor G z a b)) =
        ∑ q : Fin 4, ∑ r : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          (∑ j : Fin 4, M⁻¹ q j * M⁻¹ a j) * (∑ k : Fin 4, M⁻¹ r k * M⁻¹ b k) *
            ricciTensor G z q r * ricciTensor G z a b := by
      have hexp : ∀ j k : Fin 4,
          (∑ q : Fin 4, ∑ r : Fin 4, M⁻¹ q j * M⁻¹ r k * ricciTensor G z q r) *
          (∑ a : Fin 4, ∑ b : Fin 4, M⁻¹ a j * M⁻¹ b k * ricciTensor G z a b) =
          ∑ q : Fin 4, ∑ r : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
            (M⁻¹ q j * M⁻¹ a j) * (M⁻¹ r k * M⁻¹ b k) * ricciTensor G z q r * ricciTensor G z a b := by
        intro j k
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hexp]
      -- Swap `(j, k)` inside `(q, r, a, b)`!
      let e6 : (Fin 4 × Fin 4) × (Fin 4 → Fin 4) ≃ (Fin 4 → Fin 4) × (Fin 4 × Fin 4) := Equiv.prodComm _ _
      trans (∑ I : Fin 4 → Fin 4, ∑ p : Fin 4 × Fin 4,
          (M⁻¹ (I 0) p.1 * M⁻¹ (I 2) p.1) * (M⁻¹ (I 1) p.2 * M⁻¹ (I 3) p.2) *
            ricciTensor G z (I 0) (I 1) * ricciTensor G z (I 2) (I 3))
      · rw [← Fintype.sum_prod_type (f := fun p : Fin 4 × Fin 4 =>
            ∑ q : Fin 4, ∑ r : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
              (M⁻¹ q p.1 * M⁻¹ a p.1) * (M⁻¹ r p.2 * M⁻¹ b p.2) * ricciTensor G z q r * ricciTensor G z a b)]
        simp_rw [← sum_fin4_fun (fun q r a b => (M⁻¹ q _ * M⁻¹ a _) * (M⁻¹ r _ * M⁻¹ b _) *
          ricciTensor G z q r * ricciTensor G z a b)]
        exact Finset.sum_comm
      · rw [sum_fin4_fun (fun q r a b => ∑ p : Fin 4 × Fin 4,
            (M⁻¹ q p.1 * M⁻¹ a p.1) * (M⁻¹ r p.2 * M⁻¹ b p.2) * ricciTensor G z q r * ricciTensor G z a b)]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Fintype.sum_prod_type]
        have hsep : (∑ j : Fin 4, M⁻¹ q j * M⁻¹ a j) * (∑ k : Fin 4, M⁻¹ r k * M⁻¹ b k) *
            ricciTensor G z q r * ricciTensor G z a b =
            ∑ j : Fin 4, ∑ k : Fin 4, (M⁻¹ q j * M⁻¹ a j) * (M⁻¹ r k * M⁻¹ b k) *
              ricciTensor G z q r * ricciTensor G z a b := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact hsep.symm
    rw [h1']
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [hGinv_ent q a, hGinv_ent r b]
  have hsc_eq : scalarCurv G z = ∑ j : Fin 4, ∑ a : Fin 4, R' a j j a := by
    simp_rw [hRic'_eq]
    unfold scalarCurv
    calc (∑ q : Fin 4, ∑ r : Fin 4, (G z)⁻¹ q r * ricciTensor G z q r)
        = ∑ q : Fin 4, ∑ r : Fin 4, ∑ j : Fin 4, M⁻¹ q j * M⁻¹ r j * ricciTensor G z q r := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by
            rw [hGinv_ent q r, Finset.sum_mul]
      _ = ∑ j : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, M⁻¹ q j * M⁻¹ r j * ricciTensor G z q r := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have hpf' := pfaffianSum_orthonormal R' hR'1 hR'2 hR'3
  rw [← hnorm_eq, ← hric_eq, ← hsc_eq] at hpf'
  have hdet_mul : (G z).det * (M⁻¹.det)^2 = 1 := by
    rw [hG_eq, Matrix.det_mul, Matrix.det_transpose, ← sq, ← mul_pow, ← Matrix.det_mul,
      hM_mul_inv, Matrix.det_one, one_pow]
  have hdet_inv_ne : (M⁻¹.det)^2 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdet_mul; exact zero_ne_one hdet_mul
  have hpf_R : pfaffianSum R = pfaffianSum R' * (G z).det := by
    rw [hpf_pull]
    calc pfaffianSum R = 1 * pfaffianSum R := (one_mul _).symm
      _ = ((G z).det * (M⁻¹.det)^2) * pfaffianSum R := by rw [hdet_mul]
      _ = (M⁻¹.det)^2 * pfaffianSum R * (G z).det := by ring
  rw [hpf_R, hpf']
  unfold gaussBonnetDensity
  ring

/-- On an Einstein point `Ric = c • G`, `gaussBonnetDensity = curvatureNormSq`. -/
private lemma gaussBonnetDensity_eq_curvatureNormSq_of_einstein {G : MetricCoefficients}
    {z : Coordinates} (h : IsSmoothMetricAt G z) {c : ℝ}
    (hEin : ∀ j k, ricciTensor G z j k = c * G z j k) :
    gaussBonnetDensity G z = curvatureNormSq G z := by
  have hinv : (G z)⁻¹ * G z = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne')
  have hdel : ∀ i j : Fin 4, (∑ k : Fin 4, (G z)⁻¹ i k * G z k j) = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j :=
    fun i j => by simpa [Matrix.mul_apply] using congrFun (congrFun hinv i) j
  have hsc : scalarCurv G z = 4 * c := by
    unfold scalarCurv
    simp_rw [hEin]
    calc (∑ j : Fin 4, ∑ k : Fin 4, (G z)⁻¹ j k * (c * G z j k))
        = c * ∑ j : Fin 4, ∑ k : Fin 4, (G z)⁻¹ j k * G z k j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [h.symm.apply j k]; ring
      _ = c * ∑ j : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) j j := by simp_rw [hdel]
      _ = 4 * c := by simp [Matrix.one_apply_eq]; ring
  have hric : ricciNormSq G z = 4 * c^2 := by
    unfold ricciNormSq
    simp_rw [hEin]
    have hstep : ∀ j k a : Fin 4,
        (∑ b : Fin 4, (G z)⁻¹ j a * (G z)⁻¹ k b * (c * G z j k) * (c * G z a b)) =
        c^2 * (G z)⁻¹ j a * G z j k * (1 : Matrix (Fin 4) (Fin 4) ℝ) k a := by
      intro j k a
      rw [← hdel k a, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by rw [h.symm.apply a b]; ring
    simp_rw [hstep]
    have hstep2 : ∀ j k : Fin 4,
        (∑ a : Fin 4, c^2 * (G z)⁻¹ j a * G z j k * (1 : Matrix (Fin 4) (Fin 4) ℝ) k a) =
        c^2 * ((G z)⁻¹ j k * G z k j) := by
      intro j k
      rw [Finset.sum_eq_single k]
      · simp [Matrix.one_apply_eq, h.symm.apply j k]; ring
      · intro a _ hak; simp [Matrix.one_apply_ne (Ne.symm hak)]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    simp_rw [hstep2, ← Finset.mul_sum, hdel]
    simp [Matrix.one_apply_eq]; ring
  unfold gaussBonnetDensity
  rw [hsc, hric]; ring

/-- General-metric pointwise Berger bound: `|sec| ≤ 1` at `z` implies `gaussBonnetDensity G z ≤ 4608`. -/
private lemma gaussBonnetDensity_le_of_unitSectional {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z)
    (hsec : ∀ v w : Coordinates,
      |∑ a : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        curvature G z a i j k * G z a l * v i * w j * w k * v l| ≤
      metricPairing (G z) v v * metricPairing (G z) w w - (metricPairing (G z) v w)^2) :
    gaussBonnetDensity G z ≤ 4608 := by
  rcases posDef_exists_factor h.2.2 with ⟨M, hM, hG_eq⟩
  have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  have hM_inv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
  have hGinv : (G z)⁻¹ = M⁻¹ * (M⁻¹)ᵀ := by
    have hmul : (M⁻¹ * (M⁻¹)ᵀ) * G z = 1 := by
      rw [hG_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (M⁻¹)ᵀ, ← Matrix.transpose_mul,
        hM_mul_inv, Matrix.transpose_one, Matrix.one_mul, hM_inv_mul]
    exact Matrix.inv_eq_left_inv hmul
  let R (i j k l : Fin 4) : ℝ := curvatureCovariant G z (vec4 i j k l)
  let R' (i j k l : Fin 4) : ℝ :=
    ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
      M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l * R p q r s
  have hR1 : ∀ i j k l, R i j k l = -R j i k l := fun i j k l => curvatureCovariant_antisymm_ij G z i j k l
  have hR2 : ∀ i j k l, R i j k l = -R i j l k := fun i j k l => curvatureCovariant_antisymm_kl h i j k l
  have hR3 : ∀ i j k l, R i j k l = R k l i j := fun i j k l => curvatureCovariant_pair_symm h i j k l
  have hRb : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0 := fun i j k l => curvatureCovariant_first_bianchi h i j k l
  have hR'1 : ∀ i j k l, R' i j k l = -R' j i k l := by
    intro i j k l; simp only [R', ← Finset.sum_neg_distrib]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [hR1 q p r s]; ring
  have hR'2 : ∀ i j k l, R' i j k l = -R' i j l k := by
    intro i j k l; simp only [R', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by rw [hR2 p q s r]; ring
  have hR'3 : ∀ i j k l, R' i j k l = R' k l i j := by
    intro i j k l; simp only [R']
    let sw : (Fin 4 → Fin 4) ≃ (Fin 4 → Fin 4) :=
      { toFun := fun I => vec4 (I 2) (I 3) (I 0) (I 1)
        invFun := fun I => vec4 (I 2) (I 3) (I 0) (I 1)
        left_inv := fun I => by ext u; fin_cases u <;> rfl
        right_inv := fun I => by ext u; fin_cases u <;> rfl }
    rw [← sum_fin4_fun (fun p q r s => M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l * R p q r s),
        ← sum_fin4_fun (fun p q r s => M⁻¹ p k * M⁻¹ q l * M⁻¹ r i * M⁻¹ s j * R p q r s)]
    refine Fintype.sum_equiv sw _ _ fun I => ?_
    change M⁻¹ (I 0) i * M⁻¹ (I 1) j * M⁻¹ (I 2) k * M⁻¹ (I 3) l * R (I 0) (I 1) (I 2) (I 3) =
      M⁻¹ (I 2) k * M⁻¹ (I 3) l * M⁻¹ (I 0) i * M⁻¹ (I 1) j * R (I 2) (I 3) (I 0) (I 1)
    rw [hR3 (I 0) (I 1) (I 2) (I 3)]; ring
  have hR'b : ∀ i j k l, R' i j k l + R' j k i l + R' k i j l = 0 := by
    intro i j k l
    have hcyc1 : R' j k i l = ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
        M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l * R q r p s := by
      let sw : (Fin 4 → Fin 4) ≃ (Fin 4 → Fin 4) :=
        { toFun := fun I => vec4 (I 2) (I 0) (I 1) (I 3)
          invFun := fun I => vec4 (I 1) (I 2) (I 0) (I 3)
          left_inv := fun I => by ext u; fin_cases u <;> rfl
          right_inv := fun I => by ext u; fin_cases u <;> rfl }
      simp only [R']
      rw [← sum_fin4_fun (fun p q r s => M⁻¹ p j * M⁻¹ q k * M⁻¹ r i * M⁻¹ s l * R p q r s),
          ← sum_fin4_fun (fun p q r s => M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l * R q r p s)]
      refine Fintype.sum_equiv sw _ _ fun I => ?_
      change M⁻¹ (I 0) j * M⁻¹ (I 1) k * M⁻¹ (I 2) i * M⁻¹ (I 3) l * R (I 0) (I 1) (I 2) (I 3) =
        M⁻¹ (I 2) i * M⁻¹ (I 0) j * M⁻¹ (I 1) k * M⁻¹ (I 3) l * R (I 0) (I 1) (I 2) (I 3)
      ring
    have hcyc2 : R' k i j l = ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
        M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l * R r p q s := by
      let sw : (Fin 4 → Fin 4) ≃ (Fin 4 → Fin 4) :=
        { toFun := fun I => vec4 (I 1) (I 2) (I 0) (I 3)
          invFun := fun I => vec4 (I 2) (I 0) (I 1) (I 3)
          left_inv := fun I => by ext u; fin_cases u <;> rfl
          right_inv := fun I => by ext u; fin_cases u <;> rfl }
      simp only [R']
      rw [← sum_fin4_fun (fun p q r s => M⁻¹ p k * M⁻¹ q i * M⁻¹ r j * M⁻¹ s l * R p q r s),
          ← sum_fin4_fun (fun p q r s => M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l * R r p q s)]
      refine Fintype.sum_equiv sw _ _ fun I => ?_
      change M⁻¹ (I 0) k * M⁻¹ (I 1) i * M⁻¹ (I 2) j * M⁻¹ (I 3) l * R (I 0) (I 1) (I 2) (I 3) =
        M⁻¹ (I 1) i * M⁻¹ (I 2) j * M⁻¹ (I 0) k * M⁻¹ (I 3) l * R (I 0) (I 1) (I 2) (I 3)
      ring
    rw [hcyc1, hcyc2]
    simp only [R', ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ =>
      Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
    have hb := hRb p q r s
    calc M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l * R p q r s +
          M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l * R q r p s +
          M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l * R r p q s
        = M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l * (R p q r s + R q r p s + R r p q s) := by ring
      _ = 0 := by rw [hb, mul_zero]
  have hsec' : ∀ v w : Fin 4 → ℝ,
      |∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, R' i j k l * v i * w j * w k * v l| ≤
        (∑ i : Fin 4, (v i)^2) * (∑ j : Fin 4, (w j)^2) - (∑ i : Fin 4, v i * w i)^2 := by
    intro v w
    let v' : Coordinates := (EuclideanSpace.equiv (Fin 4) ℝ).symm (M⁻¹.mulVec v)
    let w' : Coordinates := (EuclideanSpace.equiv (Fin 4) ℝ).symm (M⁻¹.mulVec w)
    have hpair : ∀ x y : Fin 4 → ℝ,
        metricPairing (G z) ((EuclideanSpace.equiv (Fin 4) ℝ).symm (M⁻¹.mulVec x))
          ((EuclideanSpace.equiv (Fin 4) ℝ).symm (M⁻¹.mulVec y)) = ∑ i : Fin 4, x i * y i := by
      intro x y
      unfold metricPairing
      change (∑ i : Fin 4, ∑ j : Fin 4, G z i j * (M⁻¹.mulVec x) i * (M⁻¹.mulVec y) j) = ∑ i : Fin 4, x i * y i
      have hdot : (∑ i : Fin 4, ∑ j : Fin 4, G z i j * (M⁻¹.mulVec x) i * (M⁻¹.mulVec y) j) =
          (M⁻¹.mulVec x) ⬝ᵥ (G z).mulVec (M⁻¹.mulVec y) := by
        let ux := M⁻¹.mulVec x
        let uy := M⁻¹.mulVec y
        change (∑ i : Fin 4, ∑ j : Fin 4, G z i j * ux i * uy j) = ux ⬝ᵥ (G z).mulVec uy
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hdot]
      calc (M⁻¹.mulVec x) ⬝ᵥ (G z).mulVec (M⁻¹.mulVec y)
          = (M⁻¹.mulVec x) ⬝ᵥ (Mᵀ * M).mulVec (M⁻¹.mulVec y) := by rw [hG_eq]
        _ = (M⁻¹.mulVec x) ⬝ᵥ ((Mᵀ * M) * M⁻¹).mulVec y := by rw [Matrix.mulVec_mulVec]
        _ = (M⁻¹.mulVec x) ⬝ᵥ Mᵀ.mulVec y := by rw [Matrix.mul_assoc, hM_mul_inv, Matrix.mul_one]
        _ = ((M⁻¹.mulVec x) ᵥ* Mᵀ) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
        _ = (M.mulVec (M⁻¹.mulVec x)) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
        _ = ((M * M⁻¹).mulVec x) ⬝ᵥ y := by rw [Matrix.mulVec_mulVec]
        _ = ∑ i : Fin 4, x i * y i := by rw [hM_mul_inv, Matrix.one_mulVec]; rfl
    have hLHS_eq : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, R' i j k l * v i * w j * w k * v l) =
        ∑ a : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
          curvature G z a p q r * G z a s * v' p * w' q * w' r * v' s := by
      have hv' : ∀ p, v' p = ∑ i : Fin 4, M⁻¹ p i * v i := fun _ => rfl
      have hw' : ∀ q, w' q = ∑ j : Fin 4, M⁻¹ q j * w j := fun _ => rfl
      have hR_exp : (∑ a : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
          curvature G z a p q r * G z a s * v' p * w' q * w' r * v' s) =
          ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4, R p q r s * v' p * w' q * w' r * v' s := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [R, curvatureCovariant, vec4, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hR_exp]
      simp_rw [hv', hw']
      -- Both sides equal the 8-fold sum over `(i,j,k,l,p,q,r,s)`!
      trans (∑ I : Fin 4 → Fin 4, ∑ P : Fin 4 → Fin 4,
          M⁻¹ (P 0) (I 0) * M⁻¹ (P 1) (I 1) * M⁻¹ (P 2) (I 2) * M⁻¹ (P 3) (I 3) *
            R (P 0) (P 1) (P 2) (P 3) * v (I 0) * w (I 1) * w (I 2) * v (I 3))
      · rw [sum_fin4_fun (fun i j k l => ∑ P : Fin 4 → Fin 4,
            M⁻¹ (P 0) i * M⁻¹ (P 1) j * M⁻¹ (P 2) k * M⁻¹ (P 3) l *
              R (P 0) (P 1) (P 2) (P 3) * v i * w j * w k * v l)]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [sum_fin4_fun (fun p q r s => M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l * R p q r s * v i * w j * w k * v l)]
        simp only [R', Finset.sum_mul]
      · rw [Finset.sum_comm, sum_fin4_fun (fun p q r s => ∑ I : Fin 4 → Fin 4,
            M⁻¹ p (I 0) * M⁻¹ q (I 1) * M⁻¹ r (I 2) * M⁻¹ s (I 3) *
              R p q r s * v (I 0) * w (I 1) * w (I 2) * v (I 3))]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [sum_fin4_fun (fun i j k l => M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l * R p q r s * v i * w j * w k * v l)]
        have hexp : R p q r s * (∑ i : Fin 4, M⁻¹ p i * v i) * (∑ j : Fin 4, M⁻¹ q j * w j) *
            (∑ k : Fin 4, M⁻¹ r k * w k) * (∑ l : Fin 4, M⁻¹ s l * v l) =
            ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
              M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l * R p q r s * v i * w j * w k * v l := by
          rw [mul_sum4]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
        exact hexp.symm
    have h0 := hsec v' w'
    rw [← hLHS_eq, hpair v v, hpair w w, hpair v w] at h0
    simpa [sq] using h0
  have hbd := berger_orthonormal_entry_bound R' hR'1 hR'2 hR'3 hR'b hsec'
  -- Now bound `gaussBonnetDensity G z` via `pfaffianSum_eq_gaussBonnet`!
  -- Wait: `pfaffianSum_eq_gaussBonnet` already gave `4 * gaussBonnetDensity * det G = pfaffianSum R = det G * pfaffianSum R'`,
  -- so `gaussBonnetDensity G z = (∑ (R')^2 - 4 * ∑ (Ric')^2 + (s')^2)`!
  -- Actually `|pfaffianSum R'| ≤ 24 * 24 * 9 = 5184`, OR directly from `pfaffianSum_orthonormal`:
  have hpf_eq : 4 * gaussBonnetDensity G z = pfaffianSum R' := by
    have h1 := pfaffianSum_eq_gaussBonnet h
    have hpf_pull : pfaffianSum R' * (G z).det = pfaffianSum R := by
      have hp := pfaffianSum_pullback M⁻¹ R
      have hdet_mul : (G z).det * (M⁻¹.det)^2 = 1 := by
        rw [hG_eq, Matrix.det_mul, Matrix.det_transpose, ← sq, ← mul_pow, ← Matrix.det_mul,
          hM_mul_inv, Matrix.det_one, one_pow]
      calc pfaffianSum R' * (G z).det = ((M⁻¹.det)^2 * pfaffianSum R) * (G z).det := by rw [hp]
        _ = ((G z).det * (M⁻¹.det)^2) * pfaffianSum R := by ring
        _ = pfaffianSum R := by rw [hdet_mul, one_mul]
    have hdet_pos := h.det_pos
    nlinarith
  have hpf_bd : pfaffianSum R' ≤ 4 * 4608 := by
    rw [pfaffianSum_orthonormal R' hR'1 hR'2 hR'3]
    have hrm : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, (R' i j k l)^2) ≤ 2304 := by
      calc (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, (R' i j k l)^2)
          ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, ∑ _k : Fin 4, ∑ _l : Fin 4, (9 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
            have := hbd i j k l
            nlinarith [sq_abs (R' i j k l), abs_nonneg (R' i j k l)]
        _ = 2304 := by norm_num
    have hric_nn : 0 ≤ ∑ j : Fin 4, ∑ k : Fin 4, (∑ a : Fin 4, R' a j k a)^2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsc_abs : |∑ j : Fin 4, ∑ a : Fin 4, R' a j j a| ≤ 48 := by
      calc |∑ j : Fin 4, ∑ a : Fin 4, R' a j j a|
          ≤ ∑ j : Fin 4, ∑ a : Fin 4, |R' a j j a| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _j : Fin 4, ∑ _a : Fin 4, (3 : ℝ) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => hbd a j j a
        _ = 48 := by norm_num
    have hsc_sq : (∑ j : Fin 4, ∑ a : Fin 4, R' a j j a)^2 ≤ 2304 := by
      nlinarith [sq_abs (∑ j : Fin 4, ∑ a : Fin 4, R' a j j a), abs_nonneg (∑ j : Fin 4, ∑ a : Fin 4, R' a j j a)]
    linarith
  linarith

end CurvatureInvariants


-- Part C1: Euclidean diffeomorphism pullback laws for G, Γ, R, Ric, Gauss-Bonnet, Einstein, and |sec| ≤ 1.

section ChartPullback

private def jacobianMat (τ : Coordinates → Coordinates) (y : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun r c => (fderiv ℝ τ y (basisVec c)) r

private lemma contDiffAt_jacobianMat {τ : Coordinates → Coordinates} {y₀ : Coordinates}
    (hτ : ContDiffAt ℝ ∞ τ y₀) (r c : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => jacobianMat τ y r c) y₀ := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ τ) y₀ := hτ.fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ τ y (basisVec c)) y₀ :=
    (ContinuousLinearMap.apply ℝ Coordinates (basisVec c)).contDiff.contDiffAt.comp y₀ h1
  exact (EuclideanSpace.proj r).contDiff.contDiffAt.comp y₀ h2

private lemma jacobianMat_eq_coordDeriv {τ : Coordinates → Coordinates} {y₀ : Coordinates}
    (hτ : DifferentiableAt ℝ τ y₀) (r c : Fin 4) :
    jacobianMat τ y₀ r c = coordinateDerivative c (fun y => τ y r) y₀ := by
  have hcomp := (EuclideanSpace.proj r).hasFDerivAt.comp y₀ hτ.hasFDerivAt
  have hval := congrArg (fun L => L (basisVec c)) hcomp.fderiv
  exact hval.symm

private lemma jacobianMat_deriv_symm {τ : Coordinates → Coordinates} {y₀ : Coordinates}
    (hτ : ContDiffAt ℝ ∞ τ y₀) (r i k : Fin 4) :
    coordinateDerivative k (fun y => jacobianMat τ y r i) y₀ =
      coordinateDerivative i (fun y => jacobianMat τ y r k) y₀ := by
  have hτ_ev : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ τ y :=
    ((hτ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun y hy =>
      hy.differentiableAt (by simp)
  have heq : ∀ c : Fin 4, (fun y => jacobianMat τ y r c) =ᶠ[𝓝 y₀]
      fun y => coordinateDerivative c (fun w => τ w r) y := fun c =>
    hτ_ev.mono fun y hy => jacobianMat_eq_coordDeriv hy r c
  rw [coordDeriv_congr (heq i), coordDeriv_congr (heq k)]
  have hcomp : ContDiffAt ℝ 2 (fun w => τ w r) y₀ :=
    ((EuclideanSpace.proj r).contDiff.contDiffAt.comp y₀ hτ).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  exact coordDeriv_comm hcomp

private lemma isSmoothMetricAt_pullback {τ : Coordinates → Coordinates}
    {G₁ G₂ : MetricCoefficients} {y₀ : Coordinates}
    (hτ_ev : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ τ y) (hJ : (jacobianMat τ y₀).det ≠ 0)
    (hG₁ : IsSmoothMetricAt G₁ (τ y₀))
    (hrel : ∀ᶠ y in 𝓝 y₀, G₂ y = (jacobianMat τ y)ᵀ * G₁ (τ y) * jacobianMat τ y) :
    IsSmoothMetricAt G₂ y₀ := by
  have hτ : ContDiffAt ℝ ∞ τ y₀ := hτ_ev.self_of_nhds
  have hcd_ev : ∀ᶠ y in 𝓝 y₀, ∀ a b : Fin 4, ContDiffAt ℝ ∞ (fun w => G₂ w a b) y := by
    filter_upwards [eventually_eventually_nhds.mpr hrel, hτ_ev, hτ.continuousAt.eventually hG₁.2.1] with y hrely hτy hG₁y a b
    have hG₂_ent : (fun w => G₂ w a b) =ᶠ[𝓝 y]
        fun w => ∑ p : Fin 4, ∑ q : Fin 4, jacobianMat τ w p a * jacobianMat τ w q b * G₁ (τ w) p q := by
      filter_upwards [hrely] with w hw
      rw [hw]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    refine ContDiffAt.congr_of_eventuallyEq ?_ hG₂_ent
    refine ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ => ?_
    exact ((contDiffAt_jacobianMat hτy p a).mul (contDiffAt_jacobianMat hτy q b)).mul
      ((hG₁y.2 p q).comp y hτy)
  refine ⟨hcd_ev.self_of_nhds, ?_, ?_⟩
  · filter_upwards [hrel, hτ.continuousAt.eventually hG₁.2.1, hcd_ev] with y hy hsym hcdy
    refine ⟨?_, hcdy⟩
    rw [hy]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hsym.1.apply p q]; ring
  · rw [hrel.self_of_nhds]
    have hJinj : Function.Injective (jacobianMat τ y₀).mulVec := by
      intro x₁ x₂ hx
      have hinv := Matrix.nonsing_inv_mul (jacobianMat τ y₀) (isUnit_iff_ne_zero.mpr hJ)
      calc x₁ = (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec x₁ := (Matrix.one_mulVec x₁).symm
        _ = ((jacobianMat τ y₀)⁻¹ * jacobianMat τ y₀).mulVec x₁ := by rw [hinv]
        _ = (jacobianMat τ y₀)⁻¹.mulVec ((jacobianMat τ y₀).mulVec x₁) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (jacobianMat τ y₀)⁻¹.mulVec ((jacobianMat τ y₀).mulVec x₂) := by rw [hx]
        _ = ((jacobianMat τ y₀)⁻¹ * jacobianMat τ y₀).mulVec x₂ := Matrix.mulVec_mulVec _ _ _
        _ = x₂ := by rw [hinv, Matrix.one_mulVec]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hG₁.2.2.conjTranspose_mul_mul_same hJinj

private lemma christoffel_pullback {τ : Coordinates → Coordinates}
    {G₁ G₂ : MetricCoefficients} {y₀ : Coordinates}
    (hτ_ev : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ τ y) (hJ : (jacobianMat τ y₀).det ≠ 0)
    (hG₁ : IsSmoothMetricAt G₁ (τ y₀))
    (hrel : ∀ᶠ y in 𝓝 y₀, G₂ y = (jacobianMat τ y)ᵀ * G₁ (τ y) * jacobianMat τ y)
    (a i j : Fin 4) :
    christoffel G₂ y₀ a i j =
      (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
        (jacobianMat τ y₀)⁻¹ a u * jacobianMat τ y₀ m i * jacobianMat τ y₀ n j *
          christoffel G₁ (τ y₀) u m n) +
      ∑ r : Fin 4, (jacobianMat τ y₀)⁻¹ a r * coordinateDerivative i (fun y => jacobianMat τ y r j) y₀ := by
  have hτ : ContDiffAt ℝ ∞ τ y₀ := hτ_ev.self_of_nhds
  let J := jacobianMat τ y₀
  have hJ_unit : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hJ_inv_mul : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ_unit
  have hJ_mul_inv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ_unit
  have hG₂_sm : IsSmoothMetricAt G₂ y₀ := isSmoothMetricAt_pullback hτ_ev hJ hG₁ hrel
  -- Express `∂_k G₂ r s` via product rule + chain rule!
  have hdG₂ : ∀ k r s : Fin 4,
      coordinateDerivative k (fun y => G₂ y r s) y₀ =
      (∑ p : Fin 4, ∑ q : Fin 4,
        (coordinateDerivative k (fun y => jacobianMat τ y p r) y₀ * J q s +
         J p r * coordinateDerivative k (fun y => jacobianMat τ y q s) y₀) * G₁ (τ y₀) p q) +
      (∑ p : Fin 4, ∑ q : Fin 4, ∑ m : Fin 4,
        J p r * J q s * J m k * coordinateDerivative m (fun w => G₁ w p q) (τ y₀)) := by
    intro k r s
    have heq : (fun y => G₂ y r s) =ᶠ[𝓝 y₀]
        fun y => ∑ p : Fin 4, ∑ q : Fin 4, jacobianMat τ y p r * jacobianMat τ y q s * G₁ (τ y) p q := by
      filter_upwards [hrel] with y hy
      rw [hy]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [coordDeriv_congr heq]
    have hdiff_J : ∀ p c, DifferentiableAt ℝ (fun y => jacobianMat τ y p c) y₀ := fun p c =>
      (contDiffAt_jacobianMat hτ p c).differentiableAt (by simp)
    have hdiff_G₁ : ∀ p q, DifferentiableAt ℝ (fun y => G₁ (τ y) p q) y₀ := fun p q =>
      ((hG₁.1 p q).comp y₀ hτ).differentiableAt (by simp)
    rw [coordDeriv_sum Finset.univ (fun p _ => DifferentiableAt.fun_sum fun q _ =>
      ((hdiff_J p r).fun_mul (hdiff_J q s)).fun_mul (hdiff_G₁ p q))]
    have hinner : ∀ p : Fin 4,
        coordinateDerivative k (fun y => ∑ q : Fin 4, jacobianMat τ y p r * jacobianMat τ y q s * G₁ (τ y) p q) y₀ =
        (∑ q : Fin 4, (coordinateDerivative k (fun y => jacobianMat τ y p r) y₀ * J q s +
          J p r * coordinateDerivative k (fun y => jacobianMat τ y q s) y₀) * G₁ (τ y₀) p q) +
        (∑ q : Fin 4, ∑ m : Fin 4,
          J p r * J q s * J m k * coordinateDerivative m (fun w => G₁ w p q) (τ y₀)) := by
      intro p
      rw [coordDeriv_sum Finset.univ (fun q _ => ((hdiff_J p r).fun_mul (hdiff_J q s)).fun_mul (hdiff_G₁ p q))]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [coordDeriv_mul ((hdiff_J p r).fun_mul (hdiff_J q s)) (hdiff_G₁ p q),
          coordDeriv_mul (hdiff_J p r) (hdiff_J q s),
          coordDeriv_comp ((hG₁.1 p q).differentiableAt (by simp)) (hτ.differentiableAt (by simp))]
      simp only [J, jacobianMat, Finset.mul_sum]
      ring
    simp_rw [hinner, Finset.sum_add_distrib]
  -- Form `∂_i G₂ j b + ∂_j G₂ i b - ∂_b G₂ i j` using `jacobianMat_deriv_symm` and `hG₁.symm`!
  have hcomb : ∀ b : Fin 4,
      coordinateDerivative i (fun y => G₂ y j b) y₀ +
      coordinateDerivative j (fun y => G₂ y i b) y₀ -
      coordinateDerivative b (fun y => G₂ y i j) y₀ =
      (∑ p : Fin 4, ∑ q : Fin 4,
        2 * coordinateDerivative i (fun y => jacobianMat τ y p j) y₀ * J q b * G₁ (τ y₀) p q) +
      (∑ p : Fin 4, ∑ q : Fin 4, ∑ m : Fin 4,
        J p i * J q j * J m b *
          (coordinateDerivative p (fun w => G₁ w q m) (τ y₀) +
           coordinateDerivative q (fun w => G₁ w p m) (τ y₀) -
           coordinateDerivative m (fun w => G₁ w p q) (τ y₀))) := by
    intro b
    rw [hdG₂ i j b, hdG₂ j i b, hdG₂ b i j]
    -- Part 1: the `∂J` terms simplify to `2 * ∂_i J p j * J q b * G₁ p q`!
    have hpart1 :
        (∑ p : Fin 4, ∑ q : Fin 4,
          (coordinateDerivative i (fun y => jacobianMat τ y p j) y₀ * J q b +
           J p j * coordinateDerivative i (fun y => jacobianMat τ y q b) y₀) * G₁ (τ y₀) p q) +
        (∑ p : Fin 4, ∑ q : Fin 4,
          (coordinateDerivative j (fun y => jacobianMat τ y p i) y₀ * J q b +
           J p i * coordinateDerivative j (fun y => jacobianMat τ y q b) y₀) * G₁ (τ y₀) p q) -
        (∑ p : Fin 4, ∑ q : Fin 4,
          (coordinateDerivative b (fun y => jacobianMat τ y p i) y₀ * J q j +
           J p i * coordinateDerivative b (fun y => jacobianMat τ y q j) y₀) * G₁ (τ y₀) p q) =
        ∑ p : Fin 4, ∑ q : Fin 4,
          2 * coordinateDerivative i (fun y => jacobianMat τ y p j) y₀ * J q b * G₁ (τ y₀) p q := by
      have hs1 : ∀ p, coordinateDerivative j (fun y => jacobianMat τ y p i) y₀ =
          coordinateDerivative i (fun y => jacobianMat τ y p j) y₀ := fun p => jacobianMat_deriv_symm hτ p i j
      have hs2 : ∀ q, coordinateDerivative b (fun y => jacobianMat τ y q j) y₀ =
          coordinateDerivative j (fun y => jacobianMat τ y q b) y₀ := fun q => jacobianMat_deriv_symm hτ q j b
      have hs3 : ∀ p, coordinateDerivative b (fun y => jacobianMat τ y p i) y₀ =
          coordinateDerivative i (fun y => jacobianMat τ y p b) y₀ := fun p => jacobianMat_deriv_symm hτ p i b
      simp_rw [hs1, hs2, hs3]
      -- Swap `p ↔ q` in the `J p j * ∂_i J q b * G₁ p q` term to cancel `∂_i J p b * J q j * G₁ p q`!
      have hswap_c : (∑ p : Fin 4, ∑ q : Fin 4,
          J p j * coordinateDerivative i (fun y => jacobianMat τ y q b) y₀ * G₁ (τ y₀) p q) =
          ∑ p : Fin 4, ∑ q : Fin 4,
          coordinateDerivative i (fun y => jacobianMat τ y p b) y₀ * J q j * G₁ (τ y₀) p q := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
          rw [hG₁.symm.apply p q]; ring
      have hswap_d : (∑ p : Fin 4, ∑ q : Fin 4,
          J p i * coordinateDerivative j (fun y => jacobianMat τ y q b) y₀ * G₁ (τ y₀) p q) =
          ∑ p : Fin 4, ∑ q : Fin 4,
          J p i * coordinateDerivative j (fun y => jacobianMat τ y q b) y₀ * G₁ (τ y₀) p q := rfl
      have hsplit : ∀ (f g : Fin 4 → Fin 4 → ℝ),
          (∑ p : Fin 4, ∑ q : Fin 4, (f p q + g p q) * G₁ (τ y₀) p q) =
          (∑ p : Fin 4, ∑ q : Fin 4, f p q * G₁ (τ y₀) p q) +
          (∑ p : Fin 4, ∑ q : Fin 4, g p q * G₁ (τ y₀) p q) := fun f g => by
        simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hsplit, hsplit, hsplit, hswap_c]
      have h2A : (∑ p : Fin 4, ∑ q : Fin 4,
          coordinateDerivative i (fun y => jacobianMat τ y p j) y₀ * J q b * G₁ (τ y₀) p q) +
          (∑ p : Fin 4, ∑ q : Fin 4,
          coordinateDerivative i (fun y => jacobianMat τ y p j) y₀ * J q b * G₁ (τ y₀) p q) =
          ∑ p : Fin 4, ∑ q : Fin 4,
          2 * coordinateDerivative i (fun y => jacobianMat τ y p j) y₀ * J q b * G₁ (τ y₀) p q := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => by ring
      linarith
    -- Part 2: reindex dummy `(p, q, m)` in the three `∂G₁` triple sums!
    have hpart2 :
        (∑ p : Fin 4, ∑ q : Fin 4, ∑ m : Fin 4,
          J p j * J q b * J m i * coordinateDerivative m (fun w => G₁ w p q) (τ y₀)) +
        (∑ p : Fin 4, ∑ q : Fin 4, ∑ m : Fin 4,
          J p i * J q b * J m j * coordinateDerivative m (fun w => G₁ w p q) (τ y₀)) -
        (∑ p : Fin 4, ∑ q : Fin 4, ∑ m : Fin 4,
          J p i * J q j * J m b * coordinateDerivative m (fun w => G₁ w p q) (τ y₀)) =
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ m : Fin 4,
          J p i * J q j * J m b *
            (coordinateDerivative p (fun w => G₁ w q m) (τ y₀) +
             coordinateDerivative q (fun w => G₁ w p m) (τ y₀) -
             coordinateDerivative m (fun w => G₁ w p q) (τ y₀)) := by
      have ha : (∑ p : Fin 4, ∑ q : Fin 4, ∑ m : Fin 4,
          J p j * J q b * J m i * coordinateDerivative m (fun w => G₁ w p q) (τ y₀)) =
          ∑ p : Fin 4, ∑ q : Fin 4, ∑ m : Fin 4,
          J p i * J q j * J m b * coordinateDerivative p (fun w => G₁ w q m) (τ y₀) := by
        conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun m _ => by ring
      have hb : (∑ p : Fin 4, ∑ q : Fin 4, ∑ m : Fin 4,
          J p i * J q b * J m j * coordinateDerivative m (fun w => G₁ w p q) (τ y₀)) =
          ∑ p : Fin 4, ∑ q : Fin 4, ∑ m : Fin 4,
          J p i * J q j * J m b * coordinateDerivative q (fun w => G₁ w p m) (τ y₀) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun m _ => by ring
      rw [ha, hb]
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun m _ => by ring
    linarith
  -- Now multiply by `(1/2) * (G₂ y₀)⁻¹ a b`, using `(G₂ y₀)⁻¹ = J⁻¹ * (G₁ (τ y₀))⁻¹ * (J⁻¹)ᵀ`!
  have hG₂_inv : (G₂ y₀)⁻¹ = J⁻¹ * (G₁ (τ y₀))⁻¹ * (J⁻¹)ᵀ := by
    have hmul : (J⁻¹ * (G₁ (τ y₀))⁻¹ * (J⁻¹)ᵀ) * G₂ y₀ = 1 := by
      rw [hrel.self_of_nhds]
      have hG₁_inv : (G₁ (τ y₀))⁻¹ * G₁ (τ y₀) = 1 :=
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG₁.det_pos.ne')
      calc J⁻¹ * (G₁ (τ y₀))⁻¹ * (J⁻¹)ᵀ * (Jᵀ * G₁ (τ y₀) * J)
          = J⁻¹ * (G₁ (τ y₀))⁻¹ * ((J⁻¹)ᵀ * Jᵀ) * G₁ (τ y₀) * J := by simp only [Matrix.mul_assoc]
        _ = J⁻¹ * (G₁ (τ y₀))⁻¹ * (J * J⁻¹)ᵀ * G₁ (τ y₀) * J := by rw [← Matrix.transpose_mul]
        _ = J⁻¹ * ((G₁ (τ y₀))⁻¹ * G₁ (τ y₀)) * J := by
            rw [hJ_mul_inv, Matrix.transpose_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hG₁_inv, Matrix.mul_one, hJ_inv_mul]
    exact Matrix.inv_eq_left_inv hmul
  have hG₂_inv_J : ∀ a m : Fin 4,
      (∑ b : Fin 4, (G₂ y₀)⁻¹ a b * J m b) = ∑ u : Fin 4, J⁻¹ a u * (G₁ (τ y₀))⁻¹ u m := by
    intro a m
    have hmul : (G₂ y₀)⁻¹ * Jᵀ = J⁻¹ * (G₁ (τ y₀))⁻¹ := by
      rw [hG₂_inv, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.transpose_mul, hJ_mul_inv,
        Matrix.transpose_one, Matrix.mul_one]
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hmul a) m
  have hG₂_inv_JG : ∀ a p : Fin 4,
      (∑ b : Fin 4, ∑ q : Fin 4, (G₂ y₀)⁻¹ a b * J q b * G₁ (τ y₀) p q) = J⁻¹ a p := by
    intro a p
    have hswap : (∑ b : Fin 4, ∑ q : Fin 4, (G₂ y₀)⁻¹ a b * J q b * G₁ (τ y₀) p q) =
        ∑ q : Fin 4, (∑ b : Fin 4, (G₂ y₀)⁻¹ a b * J q b) * G₁ (τ y₀) p q := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_mul]
    rw [hswap]
    simp_rw [hG₂_inv_J]
    have hmul : J⁻¹ * (G₁ (τ y₀))⁻¹ * G₁ (τ y₀) = J⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG₁.det_pos.ne'),
        Matrix.mul_one]
    have h1 := congrFun (congrFun hmul a) p
    simp only [Matrix.mul_apply] at h1
    rw [← h1]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun u _ => by
      rw [hG₁.symm.apply q p]
  unfold christoffel
  simp_rw [hcomb, mul_add, Finset.sum_add_distrib]
  rw [mul_add]
  rw [add_comm (∑ u : Fin 4, _)]
  congr 1
  · -- Term 2: `(1/2) * ∑ b, G₂⁻¹ a b * ∑ p q, 2 * ∂_i J p j * J q b * G₁ p q = ∑ r, J⁻¹ a r * ∂_i J r j`
    have hstep : (1 / 2 : ℝ) * ∑ b : Fin 4, (G₂ y₀)⁻¹ a b *
        ∑ p : Fin 4, ∑ q : Fin 4,
          2 * coordinateDerivative i (fun y => jacobianMat τ y p j) y₀ * J q b * G₁ (τ y₀) p q =
        ∑ p : Fin 4, (∑ b : Fin 4, ∑ q : Fin 4, (G₂ y₀)⁻¹ a b * J q b * G₁ (τ y₀) p q) *
          coordinateDerivative i (fun y => jacobianMat τ y p j) y₀ := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hstep]
    simp_rw [hG₂_inv_JG]
    rfl
  · -- Term 1: `(1/2) * ∑ b, G₂⁻¹ a b * ∑ p q m, J p i * J q j * J m b * (...) = ∑ u p q, J⁻¹ a u * J p i * J q j * Γ₁ u p q`
    have hstep : (1 / 2 : ℝ) * ∑ b : Fin 4, (G₂ y₀)⁻¹ a b *
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ m : Fin 4,
          J p i * J q j * J m b *
            (coordinateDerivative p (fun w => G₁ w q m) (τ y₀) +
             coordinateDerivative q (fun w => G₁ w p m) (τ y₀) -
             coordinateDerivative m (fun w => G₁ w p q) (τ y₀)) =
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ m : Fin 4,
          (1 / 2 : ℝ) * (∑ b : Fin 4, (G₂ y₀)⁻¹ a b * J m b) *
            J p i * J q j *
            (coordinateDerivative p (fun w => G₁ w q m) (τ y₀) +
             coordinateDerivative q (fun w => G₁ w p m) (τ y₀) -
             coordinateDerivative m (fun w => G₁ w p q) (τ y₀)) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hstep]
    simp_rw [hG₂_inv_J]
    -- Reorder `(p, q, m, u)` to `(u, p, q, m)`!
    have hreord : (∑ p : Fin 4, ∑ q : Fin 4, ∑ m : Fin 4,
        (1 / 2 : ℝ) * (∑ u : Fin 4, J⁻¹ a u * (G₁ (τ y₀))⁻¹ u m) * J p i * J q j *
          (coordinateDerivative p (fun w => G₁ w q m) (τ y₀) +
           coordinateDerivative q (fun w => G₁ w p m) (τ y₀) -
           coordinateDerivative m (fun w => G₁ w p q) (τ y₀))) =
        ∑ u : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
          J⁻¹ a u * J p i * J q j *
            ((1 / 2 : ℝ) * ∑ m : Fin 4, (G₁ (τ y₀))⁻¹ u m *
              (coordinateDerivative p (fun w => G₁ w q m) (τ y₀) +
               coordinateDerivative q (fun w => G₁ w p m) (τ y₀) -
               coordinateDerivative m (fun w => G₁ w p q) (τ y₀))) := by
      let sw : (Fin 4 → Fin 4) ≃ (Fin 4 → Fin 4) :=
        { toFun := fun I => vec4 (I 3) (I 0) (I 1) (I 2)
          invFun := fun I => vec4 (I 1) (I 2) (I 3) (I 0)
          left_inv := fun I => by ext k; fin_cases k <;> rfl
          right_inv := fun I => by ext k; fin_cases k <;> rfl }
      have hL : (∑ p : Fin 4, ∑ q : Fin 4, ∑ m : Fin 4,
          (1 / 2 : ℝ) * (∑ u : Fin 4, J⁻¹ a u * (G₁ (τ y₀))⁻¹ u m) * J p i * J q j *
            (coordinateDerivative p (fun w => G₁ w q m) (τ y₀) +
             coordinateDerivative q (fun w => G₁ w p m) (τ y₀) -
             coordinateDerivative m (fun w => G₁ w p q) (τ y₀))) =
          ∑ I : Fin 4 → Fin 4,
            (1 / 2 : ℝ) * J⁻¹ a (I 3) * (G₁ (τ y₀))⁻¹ (I 3) (I 2) * J (I 0) i * J (I 1) j *
              (coordinateDerivative (I 0) (fun w => G₁ w (I 1) (I 2)) (τ y₀) +
               coordinateDerivative (I 1) (fun w => G₁ w (I 0) (I 2)) (τ y₀) -
               coordinateDerivative (I 2) (fun w => G₁ w (I 0) (I 1)) (τ y₀)) := by
        rw [sum_fin4_fun (fun p q m u =>
            (1 / 2 : ℝ) * J⁻¹ a u * (G₁ (τ y₀))⁻¹ u m * J p i * J q j *
              (coordinateDerivative p (fun w => G₁ w q m) (τ y₀) +
               coordinateDerivative q (fun w => G₁ w p m) (τ y₀) -
               coordinateDerivative m (fun w => G₁ w p q) (τ y₀)))]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun m _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => by ring
      have hR : (∑ u : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
          J⁻¹ a u * J p i * J q j *
            ((1 / 2 : ℝ) * ∑ m : Fin 4, (G₁ (τ y₀))⁻¹ u m *
              (coordinateDerivative p (fun w => G₁ w q m) (τ y₀) +
               coordinateDerivative q (fun w => G₁ w p m) (τ y₀) -
               coordinateDerivative m (fun w => G₁ w p q) (τ y₀)))) =
          ∑ I : Fin 4 → Fin 4,
            (1 / 2 : ℝ) * J⁻¹ a (I 0) * (G₁ (τ y₀))⁻¹ (I 0) (I 3) * J (I 1) i * J (I 2) j *
              (coordinateDerivative (I 1) (fun w => G₁ w (I 2) (I 3)) (τ y₀) +
               coordinateDerivative (I 2) (fun w => G₁ w (I 1) (I 3)) (τ y₀) -
               coordinateDerivative (I 3) (fun w => G₁ w (I 1) (I 2)) (τ y₀)) := by
        rw [sum_fin4_fun (fun u p q m =>
            (1 / 2 : ℝ) * J⁻¹ a u * (G₁ (τ y₀))⁻¹ u m * J p i * J q j *
              (coordinateDerivative p (fun w => G₁ w q m) (τ y₀) +
               coordinateDerivative q (fun w => G₁ w p m) (τ y₀) -
               coordinateDerivative m (fun w => G₁ w p q) (τ y₀)))]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun q _ => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hL, hR]
      exact Fintype.sum_equiv sw _ _ fun I => rfl
    exact hreord

end ChartPullback

-- Part C2: Curvature pullback laws + Variational Divergence Identity (d/dt P = div V).

section CurvaturePullback

private lemma curvature_pullback {τ : Coordinates → Coordinates}
    {G₁ G₂ : MetricCoefficients} {y₀ : Coordinates}
    (hτ_ev : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ τ y) (hJ : (jacobianMat τ y₀).det ≠ 0)
    (hG₁ : IsSmoothMetricAt G₁ (τ y₀))
    (hrel : ∀ᶠ y in 𝓝 y₀, G₂ y = (jacobianMat τ y)ᵀ * G₁ (τ y) * jacobianMat τ y)
    (a i j k : Fin 4) :
    curvature G₂ y₀ a i j k =
      ∑ u : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
        (jacobianMat τ y₀)⁻¹ a u * jacobianMat τ y₀ p i * jacobianMat τ y₀ q j *
          jacobianMat τ y₀ r k * curvature G₁ (τ y₀) u p q r := by
  have hτ : ContDiffAt ℝ ∞ τ y₀ := hτ_ev.self_of_nhds
  let J := jacobianMat τ
  let K : Coordinates → Matrix (Fin 4) (Fin 4) ℝ := fun y => (J y)⁻¹
  have hJ_cd : ∀ r c, ContDiffAt ℝ ∞ (fun y => J y r c) y₀ := fun r c => contDiffAt_jacobianMat hτ r c
  have hK_cd : ∀ r c, ContDiffAt ℝ ∞ (fun y => K y r c) y₀ := fun r c =>
    contDiffAt_mat_inv hJ_cd hJ r c
  have hdet_ev : ∀ᶠ y in 𝓝 y₀, (J y).det ≠ 0 :=
    (contDiffAt_mat_det hJ_cd).continuousAt.eventually_ne hJ
  have hτ_ev2 : ∀ᶠ y in 𝓝 y₀, ∀ᶠ w in 𝓝 y, ContDiffAt ℝ ∞ τ w := eventually_eventually_nhds.mpr hτ_ev
  have hG₁_ev : ∀ᶠ y in 𝓝 y₀, IsSmoothMetricAt G₁ (τ y) := hτ.continuousAt.eventually hG₁.eventually
  have hrel_ev : ∀ᶠ y in 𝓝 y₀, ∀ᶠ w in 𝓝 y, G₂ w = (J w)ᵀ * G₁ (τ w) * J w :=
    eventually_eventually_nhds.mpr hrel
  have hΓ_ev : ∀ b c d : Fin 4, (fun y => christoffel G₂ y b c d) =ᶠ[𝓝 y₀]
      fun y => (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
          K y b u * J y m c * J y n d * christoffel G₁ (τ y) u m n) +
        ∑ r : Fin 4, K y b r * coordinateDerivative c (fun w => J w r d) y := by
    intro b c d
    filter_upwards [hτ_ev2, hdet_ev, hG₁_ev, hrel_ev] with y hτy hJy hG₁y hrely
    exact christoffel_pullback hτy hJy hG₁y hrely b c d
  -- Abbreviate values at `y₀`:
  let J₀ := J y₀
  let K₀ := K y₀
  let dJ (v r c : Fin 4) := coordinateDerivative v (fun y => J y r c) y₀
  let dK (v r c : Fin 4) := coordinateDerivative v (fun y => K y r c) y₀
  let ddJ (v w r c : Fin 4) := coordinateDerivative v (fun y => coordinateDerivative w (fun y' => J y' r c) y) y₀
  let Γ₁ (u m n : Fin 4) := christoffel G₁ (τ y₀) u m n
  let dΓ₁ (p u m n : Fin 4) := coordinateDerivative p (fun w => christoffel G₁ w u m n) (τ y₀)
  have hdJ_sym : ∀ v r c, dJ v r c = dJ c r v := fun v r c => jacobianMat_deriv_symm hτ r c v
  have hddJ_sym : ∀ v w r c, ddJ v w r c = ddJ w v r c := fun v w r c =>
    coordDeriv_comm ((hJ_cd r c).of_le (by exact WithTop.coe_le_coe.mpr le_top))
  have hdK_eq : ∀ v r c, dK v r c = -∑ s : Fin 4, ∑ t : Fin 4, K₀ r s * dJ v s t * K₀ t c :=
    fun v r c => coordDeriv_mat_inv (fun a' b' => (hJ_cd a' b').of_le (by simp)) hJ
  have hKJ : ∀ r c : Fin 4, ∑ s : Fin 4, K₀ r s * J₀ s c = (1 : Matrix (Fin 4) (Fin 4) ℝ) r c := by
    intro r c
    have h1 := Matrix.nonsing_inv_mul J₀ (isUnit_iff_ne_zero.mpr hJ)
    simpa [K₀, K, Matrix.mul_apply] using congrFun (congrFun h1 r) c
  have hJK : ∀ r c : Fin 4, ∑ s : Fin 4, J₀ r s * K₀ s c = (1 : Matrix (Fin 4) (Fin 4) ℝ) r c := by
    intro r c
    have h1 := Matrix.mul_nonsing_inv J₀ (isUnit_iff_ne_zero.mpr hJ)
    simpa [K₀, K, Matrix.mul_apply] using congrFun (congrFun h1 r) c
  -- Compute `∂_v Γ₂ a w k` at `y₀` for arbitrary `v, w`:
  have hdΓ₂ : ∀ v w : Fin 4,
      coordinateDerivative v (fun y => christoffel G₂ y a w k) y₀ =
      (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
        (dK v a u * J₀ m w * J₀ n k + K₀ a u * dJ v m w * J₀ n k + K₀ a u * J₀ m w * dJ v n k) * Γ₁ u m n) +
      (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, ∑ p : Fin 4,
        K₀ a u * J₀ p v * J₀ m w * J₀ n k * dΓ₁ p u m n) +
      (∑ r : Fin 4, (dK v a r * dJ w r k + K₀ a r * ddJ v w r k)) := by
    intro v w
    rw [coordDeriv_congr (hΓ_ev a w k)]
    have hd1 : ∀ u m n, DifferentiableAt ℝ (fun y => K y a u * J y m w * J y n k * christoffel G₁ (τ y) u m n) y₀ :=
      fun u m n => (((((hK_cd a u).differentiableAt (by simp)).fun_mul ((hJ_cd m w).differentiableAt (by simp))).fun_mul
        ((hJ_cd n k).differentiableAt (by simp))).fun_mul (((contDiffAt_christoffel hG₁ u m n).comp y₀ hτ).differentiableAt (by simp)))
    have hd2 : ∀ r, DifferentiableAt ℝ (fun y => K y a r * coordinateDerivative w (fun y' => J y' r k) y) y₀ :=
      fun r => ((hK_cd a r).differentiableAt (by simp)).fun_mul
        ((contDiffAt_coordDeriv_infty (hJ_cd r k) w).differentiableAt (by simp))
    rw [coordDeriv_add (DifferentiableAt.fun_sum fun u _ => DifferentiableAt.fun_sum fun m _ =>
          DifferentiableAt.fun_sum fun n _ => hd1 u m n) (DifferentiableAt.fun_sum fun r _ => hd2 r),
        coordDeriv_sum Finset.univ (fun u _ => DifferentiableAt.fun_sum fun m _ =>
          DifferentiableAt.fun_sum fun n _ => hd1 u m n),
        coordDeriv_sum Finset.univ (fun r _ => hd2 r)]
    have hA : (∑ u : Fin 4, coordinateDerivative v (fun y => ∑ m : Fin 4, ∑ n : Fin 4,
          K y a u * J y m w * J y n k * christoffel G₁ (τ y) u m n) y₀) =
        (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
          (dK v a u * J₀ m w * J₀ n k + K₀ a u * dJ v m w * J₀ n k + K₀ a u * J₀ m w * dJ v n k) * Γ₁ u m n) +
        (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, ∑ p : Fin 4,
          K₀ a u * J₀ p v * J₀ m w * J₀ n k * dΓ₁ p u m n) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [coordDeriv_sum Finset.univ (fun m _ => DifferentiableAt.fun_sum fun n _ => hd1 u m n),
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [coordDeriv_sum Finset.univ (fun n _ => hd1 u m n), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hcomp_eq : coordinateDerivative v (fun y => christoffel G₁ (τ y) u m n) y₀ =
          ∑ p : Fin 4, dΓ₁ p u m n * J₀ p v := by
        rw [coordDeriv_comp ((contDiffAt_christoffel hG₁ u m n).differentiableAt (by simp)) (hτ.differentiableAt (by simp))]
        refine Finset.sum_congr rfl fun p _ => mul_comm _ _
      have hΓc : DifferentiableAt ℝ (fun y => christoffel G₁ (τ y) u m n) y₀ :=
        ((contDiffAt_christoffel hG₁ u m n).comp y₀ hτ).differentiableAt (by simp)
      have hK_d : DifferentiableAt ℝ (fun y => K y a u) y₀ := (hK_cd a u).differentiableAt (by simp)
      have hJw_d : DifferentiableAt ℝ (fun y => J y m w) y₀ := (hJ_cd m w).differentiableAt (by simp)
      have hJk_d : DifferentiableAt ℝ (fun y => J y n k) y₀ := (hJ_cd n k).differentiableAt (by simp)
      rw [coordDeriv_mul ((hK_d.fun_mul hJw_d).fun_mul hJk_d) hΓc,
          coordDeriv_mul (hK_d.fun_mul hJw_d) hJk_d,
          coordDeriv_mul hK_d hJw_d,
          hcomp_eq]
      simp only [J₀, K₀, dJ, dK, Γ₁, dΓ₁, J, Finset.mul_sum]
      have hsum_c : (∑ x : Fin 4, K y₀ a u * jacobianMat τ y₀ m w * jacobianMat τ y₀ n k *
            (coordinateDerivative x (fun w => christoffel G₁ w u m n) (τ y₀) * jacobianMat τ y₀ x v)) =
          ∑ x : Fin 4, K y₀ a u * jacobianMat τ y₀ x v * jacobianMat τ y₀ m w * jacobianMat τ y₀ n k *
            coordinateDerivative x (fun w => christoffel G₁ w u m n) (τ y₀) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum_c]; ring
    have hB : (∑ r : Fin 4, coordinateDerivative v (fun y => K y a r * coordinateDerivative w (fun y' => J y' r k) y) y₀) =
        ∑ r : Fin 4, (dK v a r * dJ w r k + K₀ a r * ddJ v w r k) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [coordDeriv_mul ((hK_cd a r).differentiableAt (by simp))
        ((contDiffAt_coordDeriv_infty (hJ_cd r k) w).differentiableAt (by simp))]
      simp only [K₀, dK, dJ, ddJ]; ring
    rw [hA, hB]
  -- Expand the quadratic sum `∑ b, Γ₂ a v b * Γ₂ b w k` into 4 pieces:
  -- (I) Γ₁ * Γ₁, (II) Γ₁ * ∂J, (III) ∂J * Γ₁, (IV) ∂J * ∂J!
  have hquad : ∀ v w : Fin 4,
      (∑ b : Fin 4, christoffel G₂ y₀ a v b * christoffel G₂ y₀ b w k) =
      (∑ u : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ c : Fin 4,
        K₀ a u * J₀ p v * J₀ q w * J₀ r k * (Γ₁ u p c * Γ₁ c q r)) +
      (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, K₀ a u * J₀ m v * dJ w n k * Γ₁ u m n) +
      (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, (-dK v a u) * J₀ m w * J₀ n k * Γ₁ u m n) +
      (∑ r : Fin 4, (-dK v a r) * dJ w r k) := by
    intro v w
    have h1 : ∀ b, christoffel G₂ y₀ a v b =
        (∑ u : Fin 4, ∑ p : Fin 4, ∑ c : Fin 4, K₀ a u * J₀ p v * J₀ c b * Γ₁ u p c) +
        ∑ s : Fin 4, K₀ a s * dJ v s b := fun b => christoffel_pullback hτ_ev hJ hG₁ hrel a v b
    have h2 : ∀ b, christoffel G₂ y₀ b w k =
        (∑ c' : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, K₀ b c' * J₀ q w * J₀ r k * Γ₁ c' q r) +
        ∑ t : Fin 4, K₀ b t * dJ w t k := fun b => christoffel_pullback hτ_ev hJ hG₁ hrel b w k
    simp_rw [h1, h2]
    have hexp : ∀ b : Fin 4,
        ((∑ u, ∑ p, ∑ c, K₀ a u * J₀ p v * J₀ c b * Γ₁ u p c) + ∑ s, K₀ a s * dJ v s b) *
        ((∑ c', ∑ q, ∑ r, K₀ b c' * J₀ q w * J₀ r k * Γ₁ c' q r) + ∑ t, K₀ b t * dJ w t k) =
        (∑ u, ∑ p, ∑ c, K₀ a u * J₀ p v * J₀ c b * Γ₁ u p c) * (∑ c', ∑ q, ∑ r, K₀ b c' * J₀ q w * J₀ r k * Γ₁ c' q r) +
        (∑ u, ∑ p, ∑ c, K₀ a u * J₀ p v * J₀ c b * Γ₁ u p c) * (∑ t, K₀ b t * dJ w t k) +
        (∑ s, K₀ a s * dJ v s b) * (∑ c', ∑ q, ∑ r, K₀ b c' * J₀ q w * J₀ r k * Γ₁ c' q r) +
        (∑ s, K₀ a s * dJ v s b) * (∑ t, K₀ b t * dJ w t k) := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    congr 1; congr 1; congr 1
    · -- (I) `∑ b, (J₀ c b * K₀ b c') = δ_{c, c'}`!
      have hI : ∀ c c' : Fin 4, ∑ b : Fin 4, J₀ c b * K₀ b c' = (1 : Matrix (Fin 4) (Fin 4) ℝ) c c' := hJK
      calc (∑ b : Fin 4, (∑ u, ∑ p, ∑ c, K₀ a u * J₀ p v * J₀ c b * Γ₁ u p c) *
              (∑ c', ∑ q, ∑ r, K₀ b c' * J₀ q w * J₀ r k * Γ₁ c' q r))
          = ∑ b : Fin 4, ∑ u : Fin 4, ∑ p : Fin 4, ∑ c : Fin 4, ∑ c' : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
              (J₀ c b * K₀ b c') * (K₀ a u * J₀ p v * J₀ q w * J₀ r k * (Γ₁ u p c * Γ₁ c' q r)) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ u : Fin 4, ∑ p : Fin 4, ∑ c : Fin 4, ∑ c' : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
              (∑ b : Fin 4, J₀ c b * K₀ b c') * (K₀ a u * J₀ p v * J₀ q w * J₀ r k * (Γ₁ u p c * Γ₁ c' q r)) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c' _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
        _ = ∑ u : Fin 4, ∑ p : Fin 4, ∑ c : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
              K₀ a u * J₀ p v * J₀ q w * J₀ r k * (Γ₁ u p c * Γ₁ c q r) := by
            simp_rw [hI]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ =>
              Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_eq_single c]
            · simp [Matrix.one_apply_eq]
            · intro c' _ hc'; simp [Matrix.one_apply_ne (Ne.symm hc')]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
        _ = ∑ u : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ c : Fin 4,
              K₀ a u * J₀ p v * J₀ q w * J₀ r k * (Γ₁ u p c * Γ₁ c q r) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
    · -- (II) `∑ b, J₀ c b * K₀ b t = δ_{c, t}`!
      calc (∑ b : Fin 4, (∑ u, ∑ p, ∑ c, K₀ a u * J₀ p v * J₀ c b * Γ₁ u p c) * (∑ t, K₀ b t * dJ w t k))
          = ∑ b : Fin 4, ∑ u : Fin 4, ∑ p : Fin 4, ∑ c : Fin 4, ∑ t : Fin 4,
              (J₀ c b * K₀ b t) * (K₀ a u * J₀ p v * dJ w t k * Γ₁ u p c) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ u : Fin 4, ∑ p : Fin 4, ∑ c : Fin 4, ∑ t : Fin 4,
              (∑ b : Fin 4, J₀ c b * K₀ b t) * (K₀ a u * J₀ p v * dJ w t k * Γ₁ u p c) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => by rw [Finset.sum_mul]
        _ = ∑ u : Fin 4, ∑ p : Fin 4, ∑ c : Fin 4, K₀ a u * J₀ p v * dJ w c k * Γ₁ u p c := by
            simp_rw [hJK]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ =>
              Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_eq_single c]
            · simp [Matrix.one_apply_eq]
            · intro t _ ht; simp [Matrix.one_apply_ne (Ne.symm ht)]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
    · -- (III) `∑ b s, K₀ a s * dJ v s b * K₀ b c' = -dK v a c'`!
      calc (∑ b : Fin 4, (∑ s, K₀ a s * dJ v s b) * (∑ c', ∑ q, ∑ r, K₀ b c' * J₀ q w * J₀ r k * Γ₁ c' q r))
          = ∑ c' : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
              (∑ s : Fin 4, ∑ b : Fin 4, K₀ a s * dJ v s b * K₀ b c') * J₀ q w * J₀ r k * Γ₁ c' q r := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c' _ => ?_
            conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, (-dK v a u) * J₀ m w * J₀ n k * Γ₁ u m n := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun m _ =>
              Finset.sum_congr rfl fun n _ => ?_
            rw [hdK_eq v a u, neg_neg]
    · -- (IV) `∑ b s, K₀ a s * dJ v s b * K₀ b t = -dK v a t`!
      calc (∑ b : Fin 4, (∑ s, K₀ a s * dJ v s b) * (∑ t, K₀ b t * dJ w t k))
          = ∑ t : Fin 4, (∑ s : Fin 4, ∑ b : Fin 4, K₀ a s * dJ v s b * K₀ b t) * dJ w t k := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ r : Fin 4, (-dK v a r) * dJ w r k := by
            refine Finset.sum_congr rfl fun r _ => by rw [hdK_eq v a r, neg_neg]
  -- Now combine `∂_i Γ₂ a j k - ∂_j Γ₂ a i k + ∑ b, (Γ₂ a i b * Γ₂ b j k - Γ₂ a j b * Γ₂ b i k)`!
  unfold curvature
  rw [Finset.sum_sub_distrib, hdΓ₂ i j, hdΓ₂ j i, hquad i j, hquad j i]
  -- Cancel the `dJ i m j = dJ j m i` and `ddJ i j = ddJ j i` terms!
  have hsym_mid :
      (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
        (dK i a u * J₀ m j * J₀ n k + K₀ a u * dJ i m j * J₀ n k + K₀ a u * J₀ m j * dJ i n k) * Γ₁ u m n) -
      (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
        (dK j a u * J₀ m i * J₀ n k + K₀ a u * dJ j m i * J₀ n k + K₀ a u * J₀ m i * dJ j n k) * Γ₁ u m n) +
      ((∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, K₀ a u * J₀ m i * dJ j n k * Γ₁ u m n) +
       (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, (-dK i a u) * J₀ m j * J₀ n k * Γ₁ u m n)) -
      ((∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, K₀ a u * J₀ m j * dJ i n k * Γ₁ u m n) +
       (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, (-dK j a u) * J₀ m i * J₀ n k * Γ₁ u m n)) = 0 := by
    have hcomb3 : ∀ (f₁ f₂ f₃ f₄ f₅ f₆ : Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∀ u m n, f₁ u m n - f₂ u m n + (f₃ u m n + f₄ u m n) - (f₅ u m n + f₆ u m n) = 0) →
        (∑ u, ∑ m, ∑ n, f₁ u m n) - (∑ u, ∑ m, ∑ n, f₂ u m n) +
        ((∑ u, ∑ m, ∑ n, f₃ u m n) + (∑ u, ∑ m, ∑ n, f₄ u m n)) -
        ((∑ u, ∑ m, ∑ n, f₅ u m n) + (∑ u, ∑ m, ∑ n, f₆ u m n)) = 0 := by
      intro f₁ f₂ f₃ f₄ f₅ f₆ h0
      have hjoin : (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, f₁ u m n) -
          (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, f₂ u m n) +
          ((∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, f₃ u m n) +
           (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, f₄ u m n)) -
          ((∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, f₅ u m n) +
           (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, f₆ u m n)) =
          ∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
            (f₁ u m n - f₂ u m n + (f₃ u m n + f₄ u m n) - (f₅ u m n + f₆ u m n)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hjoin]
      exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => h0 u m n
    exact hcomb3 _ _ _ _ _ _ fun u m n => by rw [hdJ_sym j m i]; ring
  have hsym_dd :
      (∑ r : Fin 4, (dK i a r * dJ j r k + K₀ a r * ddJ i j r k)) -
      (∑ r : Fin 4, (dK j a r * dJ i r k + K₀ a r * ddJ j i r k)) +
      (∑ r : Fin 4, (-dK i a r) * dJ j r k) -
      (∑ r : Fin 4, (-dK j a r) * dJ i r k) = 0 := by
    have hcomb1 : ∀ (f₁ f₂ f₃ f₄ : Fin 4 → ℝ), (∀ r, f₁ r - f₂ r + f₃ r - f₄ r = 0) →
        (∑ r, f₁ r) - (∑ r, f₂ r) + (∑ r, f₃ r) - (∑ r, f₄ r) = 0 := by
      intro f₁ f₂ f₃ f₄ h0
      have hjoin : (∑ r : Fin 4, f₁ r) - (∑ r : Fin 4, f₂ r) + (∑ r : Fin 4, f₃ r) - (∑ r : Fin 4, f₄ r) =
          ∑ r : Fin 4, (f₁ r - f₂ r + f₃ r - f₄ r) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hjoin]
      exact Finset.sum_eq_zero fun r _ => h0 r
    exact hcomb1 _ _ _ _ fun r => by rw [hddJ_sym j i r k]; ring
  -- Remaining `dΓ₁` + `Γ₁ * Γ₁` terms assemble directly into `curvature G₁ (τ y₀) u p q r`!
  have hmain :
      (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, ∑ p : Fin 4, K₀ a u * J₀ p i * J₀ m j * J₀ n k * dΓ₁ p u m n) -
      (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, ∑ p : Fin 4, K₀ a u * J₀ p j * J₀ m i * J₀ n k * dΓ₁ p u m n) +
      (∑ u : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ c : Fin 4,
        K₀ a u * J₀ p i * J₀ q j * J₀ r k * (Γ₁ u p c * Γ₁ c q r)) -
      (∑ u : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ c : Fin 4,
        K₀ a u * J₀ p j * J₀ q i * J₀ r k * (Γ₁ u p c * Γ₁ c q r)) =
      ∑ u : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
        K₀ a u * J₀ p i * J₀ q j * J₀ r k *
          (dΓ₁ p u q r - dΓ₁ q u p r + ∑ c : Fin 4, (Γ₁ u p c * Γ₁ c q r - Γ₁ u q c * Γ₁ c p r)) := by
    have hd1 : (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, ∑ p : Fin 4, K₀ a u * J₀ p i * J₀ m j * J₀ n k * dΓ₁ p u m n) =
        ∑ u : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, K₀ a u * J₀ p i * J₀ q j * J₀ r k * dΓ₁ p u q r := by
      refine Finset.sum_congr rfl fun u _ => ?_
      conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    have hd2 : (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4, ∑ p : Fin 4, K₀ a u * J₀ p j * J₀ m i * J₀ n k * dΓ₁ p u m n) =
        ∑ u : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, K₀ a u * J₀ p i * J₀ q j * J₀ r k * dΓ₁ q u p r := by
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring
    have hq2 : (∑ u : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ c : Fin 4,
          K₀ a u * J₀ p j * J₀ q i * J₀ r k * (Γ₁ u p c * Γ₁ c q r)) =
        ∑ u : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ c : Fin 4,
          K₀ a u * J₀ p i * J₀ q j * J₀ r k * (Γ₁ u q c * Γ₁ c p r) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hd1, hd2, hq2]
    simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  dsimp only [J₀, K₀, dΓ₁, Γ₁] at hmain hsym_mid hsym_dd
  linarith

private lemma curvatureCovariant_pullback {τ : Coordinates → Coordinates}
    {G₁ G₂ : MetricCoefficients} {y₀ : Coordinates}
    (hτ_ev : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ τ y) (hJ : (jacobianMat τ y₀).det ≠ 0)
    (hG₁ : IsSmoothMetricAt G₁ (τ y₀))
    (hrel : ∀ᶠ y in 𝓝 y₀, G₂ y = (jacobianMat τ y)ᵀ * G₁ (τ y) * jacobianMat τ y)
    (i j k l : Fin 4) :
    curvatureCovariant G₂ y₀ (vec4 i j k l) =
      ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
        jacobianMat τ y₀ p i * jacobianMat τ y₀ q j * jacobianMat τ y₀ r k *
          jacobianMat τ y₀ s l * curvatureCovariant G₁ (τ y₀) (vec4 p q r s) := by
  let J := jacobianMat τ y₀
  have hG₂_eq : G₂ y₀ = Jᵀ * G₁ (τ y₀) * J := hrel.self_of_nhds
  have hJK : ∀ t u : Fin 4, ∑ a : Fin 4, J t a * J⁻¹ a u = (1 : Matrix (Fin 4) (Fin 4) ℝ) t u := by
    intro t u
    have h := Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJ)
    simpa [Matrix.mul_apply] using congrFun (congrFun h t) u
  unfold curvatureCovariant
  simp only [vec4]
  have hcurv : ∀ a : Fin 4, curvature G₂ y₀ a i j k =
      ∑ u : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
        J⁻¹ a u * J p i * J q j * J r k * curvature G₁ (τ y₀) u p q r := fun a =>
    curvature_pullback hτ_ev hJ hG₁ hrel a i j k
  have hG₂_ent : ∀ a : Fin 4, G₂ y₀ a l = ∑ t : Fin 4, ∑ s : Fin 4, J t a * J s l * G₁ (τ y₀) t s := by
    intro a; rw [hG₂_eq]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring
  simp_rw [hcurv, hG₂_ent]
  calc (∑ a : Fin 4, (∑ t, ∑ s, J t a * J s l * G₁ (τ y₀) t s) *
          (∑ u, ∑ p, ∑ q, ∑ r, J⁻¹ a u * J p i * J q j * J r k * curvature G₁ (τ y₀) u p q r))
      = ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4, ∑ t : Fin 4, ∑ u : Fin 4,
          (∑ a : Fin 4, J t a * J⁻¹ a u) *
            (J p i * J q j * J r k * J s l * G₁ (τ y₀) t s * curvature G₁ (τ y₀) u p q r) := by
        have hexp7 : (∑ a : Fin 4, (∑ t, ∑ s, J t a * J s l * G₁ (τ y₀) t s) *
            (∑ u, ∑ p, ∑ q, ∑ r, J⁻¹ a u * J p i * J q j * J r k * curvature G₁ (τ y₀) u p q r)) =
            ∑ s : Fin 4, ∑ t : Fin 4, ∑ a : Fin 4, ∑ u : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
              J t a * J s l * G₁ (τ y₀) t s * (J⁻¹ a u * J p i * J q j * J r k * curvature G₁ (τ y₀) u p q r) := by
          have h1 : (∑ a : Fin 4, (∑ t, ∑ s, J t a * J s l * G₁ (τ y₀) t s) *
              (∑ u, ∑ p, ∑ q, ∑ r, J⁻¹ a u * J p i * J q j * J r k * curvature G₁ (τ y₀) u p q r)) =
              ∑ a : Fin 4, ∑ t : Fin 4, ∑ s : Fin 4, ∑ u : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
                J t a * J s l * G₁ (τ y₀) t s * (J⁻¹ a u * J p i * J q j * J r k * curvature G₁ (τ y₀) u p q r) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
          rw [h1, Finset.sum_comm]
          conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [hexp7]
        have hmove : ∀ (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
            (∑ s, ∑ t, ∑ a, ∑ u, ∑ p, ∑ q, ∑ r, f a t s u p q r) =
            ∑ p, ∑ q, ∑ r, ∑ s, ∑ t, ∑ u, ∑ a, f a t s u p q r := by
          intro f
          -- First push `a` all the way inside `u, p, q, r`
          have ha : ∀ s t, (∑ a, ∑ u, ∑ p, ∑ q, ∑ r, f a t s u p q r) =
              ∑ u, ∑ p, ∑ q, ∑ r, ∑ a, f a t s u p q r := by
            intro s t
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
          simp_rw [ha]
          -- Now reorder `(s, t, u, p, q, r)` → `(p, q, r, s, t, u)`!
          let g (s t u p q r : Fin 4) := ∑ a : Fin 4, f a t s u p q r
          change (∑ s, ∑ t, ∑ u, ∑ p, ∑ q, ∑ r, g s t u p q r) =
            ∑ p, ∑ q, ∑ r, ∑ s, ∑ t, ∑ u, g s t u p q r
          let e3 : (Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4) := Equiv.refl _
          have h3 : ∀ (h : (Fin 4 × Fin 4 × Fin 4) → (Fin 4 × Fin 4 × Fin 4) → ℝ),
              (∑ x : Fin 4 × Fin 4 × Fin 4, ∑ y : Fin 4 × Fin 4 × Fin 4, h x y) =
              ∑ y : Fin 4 × Fin 4 × Fin 4, ∑ x : Fin 4 × Fin 4 × Fin 4, h x y :=
            fun _ => Finset.sum_comm
          simpa [Fintype.sum_prod_type] using
            h3 (fun x y => g x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2)
        have hstep := hmove (fun a t s u p q r =>
          J t a * J s l * G₁ (τ y₀) t s * (J⁻¹ a u * J p i * J q j * J r k * curvature G₁ (τ y₀) u p q r))
        rw [hstep]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
          J p i * J q j * J r k * J s l * ∑ t : Fin 4, G₁ (τ y₀) t s * curvature G₁ (τ y₀) t p q r := by
        simp_rw [hJK]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_eq_single t]
        · simp [Matrix.one_apply_eq]; ring
        · intro u _ hut; simp [Matrix.one_apply_ne (Ne.symm hut)]
        · intro h'; exact (h' (Finset.mem_univ _)).elim

private lemma gaussBonnetDensity_pullback {τ : Coordinates → Coordinates}
    {G₁ G₂ : MetricCoefficients} {y₀ : Coordinates}
    (hτ_ev : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ τ y) (hJ : (jacobianMat τ y₀).det ≠ 0)
    (hG₁ : IsSmoothMetricAt G₁ (τ y₀))
    (hrel : ∀ᶠ y in 𝓝 y₀, G₂ y = (jacobianMat τ y)ᵀ * G₁ (τ y) * jacobianMat τ y) :
    gaussBonnetDensity G₂ y₀ = gaussBonnetDensity G₁ (τ y₀) := by
  have hG₂ := isSmoothMetricAt_pullback hτ_ev hJ hG₁ hrel
  have h1 := pfaffianSum_eq_gaussBonnet hG₂
  have h2 := pfaffianSum_eq_gaussBonnet hG₁
  have hpull : pfaffianSum (fun i j k l => curvatureCovariant G₂ y₀ (vec4 i j k l)) =
      (jacobianMat τ y₀).det ^ 2 *
        pfaffianSum (fun i j k l => curvatureCovariant G₁ (τ y₀) (vec4 i j k l)) := by
    have hR : (fun i j k l => curvatureCovariant G₂ y₀ (vec4 i j k l)) =
        fun i j k l => ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
          jacobianMat τ y₀ p i * jacobianMat τ y₀ q j * jacobianMat τ y₀ r k * jacobianMat τ y₀ s l *
            curvatureCovariant G₁ (τ y₀) (vec4 p q r s) := by
      ext i j k l; exact curvatureCovariant_pullback hτ_ev hJ hG₁ hrel i j k l
    rw [hR]
    exact pfaffianSum_pullback (jacobianMat τ y₀) (fun p q r s => curvatureCovariant G₁ (τ y₀) (vec4 p q r s))
  have hdet : (G₂ y₀).det = (jacobianMat τ y₀).det ^ 2 * (G₁ (τ y₀)).det := by
    rw [hrel.self_of_nhds, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hdet_pos : 0 < (G₂ y₀).det := hG₂.det_pos
  rw [hpull, h2] at h1
  rw [hdet] at h1 hdet_pos
  nlinarith

private lemma ricciTensor_pullback {τ : Coordinates → Coordinates}
    {G₁ G₂ : MetricCoefficients} {y₀ : Coordinates}
    (hτ_ev : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ τ y) (hJ : (jacobianMat τ y₀).det ≠ 0)
    (hG₁ : IsSmoothMetricAt G₁ (τ y₀))
    (hrel : ∀ᶠ y in 𝓝 y₀, G₂ y = (jacobianMat τ y)ᵀ * G₁ (τ y) * jacobianMat τ y)
    (j k : Fin 4) :
    ricciTensor G₂ y₀ j k =
      ∑ q : Fin 4, ∑ r : Fin 4, jacobianMat τ y₀ q j * jacobianMat τ y₀ r k *
        ricciTensor G₁ (τ y₀) q r := by
  let J := jacobianMat τ y₀
  have hJK : ∀ p u : Fin 4, ∑ a : Fin 4, J⁻¹ a u * J p a = (1 : Matrix (Fin 4) (Fin 4) ℝ) p u := by
    intro p u
    have h := Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJ)
    have h1 := congrFun (congrFun h p) u
    simp only [Matrix.mul_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun a _ => by ring
  unfold ricciTensor
  simp_rw [curvature_pullback hτ_ev hJ hG₁ hrel]
  calc (∑ a : Fin 4, ∑ u : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
          J⁻¹ a u * J p a * J q j * J r k * curvature G₁ (τ y₀) u p q r)
      = ∑ q : Fin 4, ∑ r : Fin 4, ∑ p : Fin 4, ∑ u : Fin 4,
          (∑ a : Fin 4, J⁻¹ a u * J p a) * (J q j * J r k * curvature G₁ (τ y₀) u p q r) := by
        -- Push `a` inside `(u, p, q, r)` and reorder `(u, p, q, r)` → `(q, r, p, u)`:
        have ha : (∑ a : Fin 4, ∑ u : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
              J⁻¹ a u * J p a * J q j * J r k * curvature G₁ (τ y₀) u p q r) =
            ∑ u : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ a : Fin 4,
              J⁻¹ a u * J p a * J q j * J r k * curvature G₁ (τ y₀) u p q r := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
        rw [ha]
        let sw : (Fin 4 → Fin 4) ≃ (Fin 4 → Fin 4) :=
          { toFun := fun I => vec4 (I 2) (I 3) (I 1) (I 0)
            invFun := fun I => vec4 (I 3) (I 2) (I 0) (I 1)
            left_inv := fun I => by ext m; fin_cases m <;> rfl
            right_inv := fun I => by ext m; fin_cases m <;> rfl }
        rw [← sum_fin4_fun (fun u p q r => ∑ a : Fin 4, J⁻¹ a u * J p a * J q j * J r k * curvature G₁ (τ y₀) u p q r),
            ← sum_fin4_fun (fun q r p u => (∑ a : Fin 4, J⁻¹ a u * J p a) * (J q j * J r k * curvature G₁ (τ y₀) u p q r))]
        refine Fintype.sum_equiv sw _ _ fun I => ?_
        change (∑ a : Fin 4, J⁻¹ a (I 0) * J (I 1) a * J (I 2) j * J (I 3) k * curvature G₁ (τ y₀) (I 0) (I 1) (I 2) (I 3)) =
          (∑ a : Fin 4, J⁻¹ a (I 0) * J (I 1) a) * (J (I 2) j * J (I 3) k * curvature G₁ (τ y₀) (I 0) (I 1) (I 2) (I 3))
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ q : Fin 4, ∑ r : Fin 4, J q j * J r k * ∑ p : Fin 4, curvature G₁ (τ y₀) p p q r := by
        simp_rw [hJK]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p]
        · simp [Matrix.one_apply_eq]
        · intro u _ hup; simp [Matrix.one_apply_ne (Ne.symm hup)]
        · intro h'; exact (h' (Finset.mem_univ _)).elim

private lemma einstein_pullback {τ : Coordinates → Coordinates}
    {G₁ G₂ : MetricCoefficients} {y₀ : Coordinates} {c : ℝ}
    (hτ_ev : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ τ y) (hJ : (jacobianMat τ y₀).det ≠ 0)
    (hG₁ : IsSmoothMetricAt G₁ (τ y₀))
    (hrel : ∀ᶠ y in 𝓝 y₀, G₂ y = (jacobianMat τ y)ᵀ * G₁ (τ y) * jacobianMat τ y)
    (hEin : ∀ q r, ricciTensor G₁ (τ y₀) q r = c * G₁ (τ y₀) q r) (j k : Fin 4) :
    ricciTensor G₂ y₀ j k = c * G₂ y₀ j k := by
  rw [ricciTensor_pullback hτ_ev hJ hG₁ hrel j k]
  simp_rw [hEin]
  rw [hrel.self_of_nhds]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring

private lemma unitSectional_pullback {τ : Coordinates → Coordinates}
    {G₁ G₂ : MetricCoefficients} {y₀ : Coordinates}
    (hτ_ev : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ τ y) (hJ : (jacobianMat τ y₀).det ≠ 0)
    (hG₁ : IsSmoothMetricAt G₁ (τ y₀))
    (hrel : ∀ᶠ y in 𝓝 y₀, G₂ y = (jacobianMat τ y)ᵀ * G₁ (τ y) * jacobianMat τ y)
    (hsec : ∀ v w : Coordinates,
      |∑ a : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        curvature G₁ (τ y₀) a i j k * G₁ (τ y₀) a l * v i * w j * w k * v l| ≤
      metricPairing (G₁ (τ y₀)) v v * metricPairing (G₁ (τ y₀)) w w - (metricPairing (G₁ (τ y₀)) v w)^2) :
    ∀ v w : Coordinates,
      |∑ a : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        curvature G₂ y₀ a i j k * G₂ y₀ a l * v i * w j * w k * v l| ≤
      metricPairing (G₂ y₀) v v * metricPairing (G₂ y₀) w w - (metricPairing (G₂ y₀) v w)^2 := by
  intro v w
  let J := jacobianMat τ y₀
  let v' : Coordinates := (EuclideanSpace.equiv (Fin 4) ℝ).symm (J.mulVec v)
  let w' : Coordinates := (EuclideanSpace.equiv (Fin 4) ℝ).symm (J.mulVec w)
  have hpair : ∀ x y : Coordinates,
      metricPairing (G₂ y₀) x y =
      metricPairing (G₁ (τ y₀)) ((EuclideanSpace.equiv (Fin 4) ℝ).symm (J.mulVec x))
        ((EuclideanSpace.equiv (Fin 4) ℝ).symm (J.mulVec y)) := by
    intro x y
    unfold metricPairing
    rw [hrel.self_of_nhds]
    have hx' : ∀ p, ((EuclideanSpace.equiv (Fin 4) ℝ).symm (J.mulVec x)) p = ∑ i : Fin 4, J p i * x i := fun _ => rfl
    have hy' : ∀ q, ((EuclideanSpace.equiv (Fin 4) ℝ).symm (J.mulVec y)) q = ∑ j : Fin 4, J q j * y j := fun _ => rfl
    simp_rw [hx', hy', Matrix.mul_apply, Matrix.transpose_apply]
    let sw : (Fin 4 → Fin 4) ≃ (Fin 4 → Fin 4) :=
      { toFun := fun I => vec4 (I 2) (I 3) (I 0) (I 1)
        invFun := fun I => vec4 (I 2) (I 3) (I 0) (I 1)
        left_inv := fun I => by ext m; fin_cases m <;> rfl
        right_inv := fun I => by ext m; fin_cases m <;> rfl }
    have hL : (∑ i : Fin 4, ∑ j : Fin 4, ∑ q : Fin 4, ∑ p : Fin 4,
          J p i * G₁ (τ y₀) p q * J q j * x i * y j) =
        ∑ I : Fin 4 → Fin 4, J (I 2) (I 0) * G₁ (τ y₀) (I 2) (I 3) * J (I 3) (I 1) * x (I 0) * y (I 1) := by
      rw [sum_fin4_fun (fun i j p q => J p i * G₁ (τ y₀) p q * J q j * x i * y j)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    have hR : (∑ p : Fin 4, ∑ q : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
          G₁ (τ y₀) p q * (J p i * x i) * (J q j * y j)) =
        ∑ I : Fin 4 → Fin 4, G₁ (τ y₀) (I 0) (I 1) * (J (I 0) (I 2) * x (I 2)) * (J (I 1) (I 3) * y (I 3)) :=
      (sum_fin4_fun _).symm
    -- Match directly:
    have hL' : (∑ i : Fin 4, ∑ j : Fin 4, (∑ q : Fin 4, (∑ p : Fin 4, J p i * G₁ (τ y₀) p q) * J q j) * x i * y j) =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ q : Fin 4, ∑ p : Fin 4, J p i * G₁ (τ y₀) p q * J q j * x i * y j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    have hR' : (∑ p : Fin 4, ∑ q : Fin 4, G₁ (τ y₀) p q * (∑ i : Fin 4, J p i * x i) * (∑ j : Fin 4, J q j * y j)) =
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, G₁ (τ y₀) p q * (J p i * x i) * (J q j * y j) := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have h1 : G₁ (τ y₀) p q * (∑ i : Fin 4, J p i * x i) = ∑ i : Fin 4, G₁ (τ y₀) p q * (J p i * x i) := Finset.mul_sum ..
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
    rw [hL', hR', hL, hR]
    refine Fintype.sum_equiv sw _ _ fun I => ?_
    change J (I 2) (I 0) * G₁ (τ y₀) (I 2) (I 3) * J (I 3) (I 1) * x (I 0) * y (I 1) =
      G₁ (τ y₀) (I 2) (I 3) * (J (I 2) (I 0) * x (I 0)) * (J (I 3) (I 1) * y (I 1))
    ring
  have hcurv_sum : ∀ (G : MetricCoefficients) (z : Coordinates) (x y : Coordinates),
      (∑ a : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        curvature G z a i j k * G z a l * x i * y j * y k * x l) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        curvatureCovariant G z (vec4 i j k l) * x i * y j * y k * x l := by
    intro G z x y
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
    simp only [curvatureCovariant, vec4, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hLHS : (∑ a : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        curvature G₂ y₀ a i j k * G₂ y₀ a l * v i * w j * w k * v l) =
      ∑ a : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
        curvature G₁ (τ y₀) a p q r * G₁ (τ y₀) a s * v' p * w' q * w' r * v' s := by
    rw [hcurv_sum G₂ y₀ v w, hcurv_sum G₁ (τ y₀) v' w']
    simp_rw [curvatureCovariant_pullback hτ_ev hJ hG₁ hrel]
    have hv' : ∀ p, v' p = ∑ i : Fin 4, J p i * v i := fun _ => rfl
    have hw' : ∀ q, w' q = ∑ j : Fin 4, J q j * w j := fun _ => rfl
    simp_rw [hv', hw']
    trans (∑ I : Fin 4 → Fin 4, ∑ P : Fin 4 → Fin 4,
        J (P 0) (I 0) * J (P 1) (I 1) * J (P 2) (I 2) * J (P 3) (I 3) *
          curvatureCovariant G₁ (τ y₀) (vec4 (P 0) (P 1) (P 2) (P 3)) * v (I 0) * w (I 1) * w (I 2) * v (I 3))
    · rw [sum_fin4_fun (fun i j k l => ∑ P : Fin 4 → Fin 4,
          J (P 0) i * J (P 1) j * J (P 2) k * J (P 3) l *
            curvatureCovariant G₁ (τ y₀) (vec4 (P 0) (P 1) (P 2) (P 3)) * v i * w j * w k * v l)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [sum_fin4_fun (fun p q r s => J p i * J q j * J r k * J s l *
        curvatureCovariant G₁ (τ y₀) (vec4 p q r s) * v i * w j * w k * v l)]
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    · rw [Finset.sum_comm, sum_fin4_fun (fun p q r s => ∑ I : Fin 4 → Fin 4,
          J p (I 0) * J q (I 1) * J r (I 2) * J s (I 3) *
            curvatureCovariant G₁ (τ y₀) (vec4 p q r s) * v (I 0) * w (I 1) * w (I 2) * v (I 3))]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [sum_fin4_fun (fun i j k l => J p i * J q j * J r k * J s l *
        curvatureCovariant G₁ (τ y₀) (vec4 p q r s) * v i * w j * w k * v l)]
      have hexp : curvatureCovariant G₁ (τ y₀) (vec4 p q r s) * (∑ i : Fin 4, J p i * v i) *
          (∑ j : Fin 4, J q j * w j) * (∑ k : Fin 4, J r k * w k) * (∑ l : Fin 4, J s l * v l) =
          ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
            J p i * J q j * J r k * J s l * curvatureCovariant G₁ (τ y₀) (vec4 p q r s) * v i * w j * w k * v l := by
        rw [mul_sum4]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      exact hexp.symm
  rw [hLHS, hpair v v, hpair w w, hpair v w]
  exact hsec v' w'

end CurvaturePullback

-- Part C3: Smooth 1-parameter metric families, Palatini identity,
-- 4D Gauss-Bonnet variational divergence identity, and vector-field pullback of transgressionField.

section VariationalIdentity

private def IsSmoothMetricFamilyAt (G : ℝ → MetricCoefficients) (t₀ : ℝ) (z₀ : Coordinates) : Prop :=
  (∀ a b, ContDiffAt ℝ ∞ (fun p : ℝ × Coordinates => G p.1 p.2 a b) (t₀, z₀)) ∧
  (∀ᶠ p in 𝓝 (t₀, z₀), (G p.1 p.2).IsSymm ∧ ∀ a b : Fin 4, ContDiffAt ℝ ∞ (fun q : ℝ × Coordinates => G q.1 q.2 a b) p) ∧
  (G t₀ z₀).PosDef

private lemma IsSmoothMetricFamilyAt.at_t {G : ℝ → MetricCoefficients} {t₀ : ℝ} {z₀ : Coordinates}
    (h : IsSmoothMetricFamilyAt G t₀ z₀) : IsSmoothMetricAt (G t₀) z₀ := by
  refine ⟨fun a b => (h.1 a b).comp z₀ (contDiffAt_const.prodMk contDiffAt_id), ?_, h.2.2⟩
  have hc : ContinuousAt (fun z : Coordinates => (t₀, z)) z₀ := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hc.eventually h.2.1] with z hz
  exact ⟨hz.1, fun a b => (hz.2 a b).comp z (contDiffAt_const.prodMk contDiffAt_id)⟩

private lemma IsSmoothMetricFamilyAt.eventually {G : ℝ → MetricCoefficients} {t₀ : ℝ} {z₀ : Coordinates}
    (h : IsSmoothMetricFamilyAt G t₀ z₀) : ∀ᶠ p in 𝓝 (t₀, z₀), IsSmoothMetricFamilyAt G p.1 p.2 := by
  have hsymm : ∀ᶠ p in 𝓝 (t₀, z₀), ∀ᶠ q in 𝓝 p, (G q.1 q.2).IsSymm ∧
      ∀ a b : Fin 4, ContDiffAt ℝ ∞ (fun r : ℝ × Coordinates => G r.1 r.2 a b) q :=
    eventually_eventually_nhds.mpr h.2.1
  let lam : ℝ := Finset.univ.inf' Finset.univ_nonempty h.2.2.isHermitian.eigenvalues
  have hlam : 0 < lam := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => h.2.2.eigenvalues_pos i
  have hnear : ∀ᶠ p in 𝓝 (t₀, z₀), ∀ i j : Fin 4, |G p.1 p.2 i j - G t₀ z₀ i j| < lam / 32 := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    have hcont : ContinuousAt (fun p : ℝ × Coordinates => |G p.1 p.2 i j - G t₀ z₀ i j|) (t₀, z₀) :=
      ((h.1 i j).continuousAt.sub continuousAt_const).abs
    exact hcont.eventually (gt_mem_nhds (by simp; linarith))
  filter_upwards [hsymm, h.2.1, hnear] with p h2 hsym hp_near
  exact ⟨hsym.2, h2, posDef_of_near_lam h.2.2 hsym.1 hp_near⟩

private lemma deriv_t_eq_fderiv {f : ℝ × Coordinates → ℝ} {t₀ : ℝ} {z₀ : Coordinates}
    (hf : DifferentiableAt ℝ f (t₀, z₀)) :
    deriv (fun s => f (s, z₀)) t₀ = fderiv ℝ f (t₀, z₀) (1, 0) := by
  have hγ : HasDerivAt (fun s : ℝ => (s, z₀)) (1, (0 : Coordinates)) t₀ :=
    (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ z₀)
  exact (hf.hasFDerivAt.comp_hasDerivAt t₀ hγ).deriv

private lemma coordDeriv_z_eq_fderiv {f : ℝ × Coordinates → ℝ} {t₀ : ℝ} {z₀ : Coordinates}
    (hf : DifferentiableAt ℝ f (t₀, z₀)) (i : Fin 4) :
    coordinateDerivative i (fun y => f (t₀, y)) z₀ = fderiv ℝ f (t₀, z₀) (0, basisVec i) := by
  have hγ : HasFDerivAt (fun y : Coordinates => (t₀, y))
      ((0 : Coordinates →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Coordinates)) z₀ :=
    (hasFDerivAt_const t₀ z₀).prodMk (hasFDerivAt_id z₀)
  have hcomp := hf.hasFDerivAt.comp z₀ hγ
  exact congrArg (fun L => L (basisVec i)) hcomp.fderiv

private lemma contDiffAt_deriv_t {f : ℝ × Coordinates → ℝ} {t₀ : ℝ} {z₀ : Coordinates}
    (hf : ContDiffAt ℝ ∞ f (t₀, z₀)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coordinates => deriv (fun s => f (s, p.2)) p.1) (t₀, z₀) := by
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) (t₀, z₀) := hf.fderiv_right (by simp)
  have hcd : ContDiffAt ℝ ∞ (fun p : ℝ × Coordinates => fderiv ℝ f p (1, 0)) (t₀, z₀) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Coordinates))).contDiff.contDiffAt.comp (t₀, z₀) hfd
  refine hcd.congr_of_eventuallyEq ?_
  filter_upwards [(hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with p hp
  exact deriv_t_eq_fderiv (hp.differentiableAt (by simp))

private lemma contDiffAt_coordDeriv_z {f : ℝ × Coordinates → ℝ} {t₀ : ℝ} {z₀ : Coordinates}
    (hf : ContDiffAt ℝ ∞ f (t₀, z₀)) (i : Fin 4) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coordinates => coordinateDerivative i (fun y => f (p.1, y)) p.2) (t₀, z₀) := by
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) (t₀, z₀) := hf.fderiv_right (by simp)
  have hcd : ContDiffAt ℝ ∞ (fun p : ℝ × Coordinates => fderiv ℝ f p (0, basisVec i)) (t₀, z₀) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec i)).contDiff.contDiffAt.comp (t₀, z₀) hfd
  refine hcd.congr_of_eventuallyEq ?_
  filter_upwards [(hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with p hp
  exact coordDeriv_z_eq_fderiv (hp.differentiableAt (by simp)) i

private lemma deriv_coordDeriv_comm {f : ℝ × Coordinates → ℝ} {t₀ : ℝ} {z₀ : Coordinates}
    (hf : ContDiffAt ℝ ∞ f (t₀, z₀)) (i : Fin 4) :
    deriv (fun s => coordinateDerivative i (fun y => f (s, y)) z₀) t₀ =
      coordinateDerivative i (fun y => deriv (fun s => f (s, y)) t₀) z₀ := by
  have hsymm := (hf.of_le (by exact WithTop.coe_le_coe.mpr le_top : (2 : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt (by simp)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) (t₀, z₀) :=
    (hf.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
  have h1ev := (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have hLHS : deriv (fun s => coordinateDerivative i (fun y => f (s, y)) z₀) t₀ =
      fderiv ℝ (fderiv ℝ f) (t₀, z₀) (1, 0) (0, basisVec i) := by
    have hev : (fun s => coordinateDerivative i (fun y => f (s, y)) z₀) =ᶠ[𝓝 t₀]
        fun s => fderiv ℝ f (s, z₀) (0, basisVec i) := by
      have hc : ContinuousAt (fun s : ℝ => (s, z₀)) t₀ := continuousAt_id.prodMk continuousAt_const
      filter_upwards [hc.eventually h1ev] with s hs
      exact coordDeriv_z_eq_fderiv (hs.differentiableAt (by simp)) i
    rw [hev.deriv_eq]
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec i)).hasFDerivAt.comp (t₀, z₀) hfd.hasFDerivAt
    have hγ : HasDerivAt (fun s : ℝ => (s, z₀)) ((1 : ℝ), (0 : Coordinates)) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ z₀)
    exact (hcomp.comp_hasDerivAt t₀ hγ).deriv
  have hRHS : coordinateDerivative i (fun y => deriv (fun s => f (s, y)) t₀) z₀ =
      fderiv ℝ (fderiv ℝ f) (t₀, z₀) (0, basisVec i) (1, 0) := by
    have hev : (fun y => deriv (fun s => f (s, y)) t₀) =ᶠ[𝓝 z₀]
        fun y => fderiv ℝ f (t₀, y) (1, 0) := by
      have hc : ContinuousAt (fun y : Coordinates => (t₀, y)) z₀ := continuousAt_const.prodMk continuousAt_id
      filter_upwards [hc.eventually h1ev] with y hy
      exact deriv_t_eq_fderiv (hy.differentiableAt (by simp))
    rw [coordDeriv_congr hev]
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Coordinates))).hasFDerivAt.comp (t₀, z₀) hfd.hasFDerivAt
    have hγ : HasFDerivAt (fun y : Coordinates => (t₀, y))
        ((0 : Coordinates →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Coordinates)) z₀ :=
      (hasFDerivAt_const t₀ z₀).prodMk (hasFDerivAt_id z₀)
    exact congrArg (fun L => L (basisVec i)) (hcomp.comp z₀ hγ).fderiv
  rw [hLHS, hRHS]
  exact hsymm.eq (1, 0) (0, basisVec i)

private lemma contDiffAt_christoffel_family {G : ℝ → MetricCoefficients} {t₀ : ℝ} {z₀ : Coordinates}
    (h : IsSmoothMetricFamilyAt G t₀ z₀) (a i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coordinates => christoffel (G p.1) p.2 a i j) (t₀, z₀) := by
  unfold christoffel
  refine ContDiffAt.mul contDiffAt_const (ContDiffAt.sum fun b _ => ?_)
  refine ContDiffAt.mul (contDiffAt_mat_inv h.1 h.at_t.det_pos.ne' a b) ?_
  exact ((contDiffAt_coordDeriv_z (h.1 j b) i).add (contDiffAt_coordDeriv_z (h.1 i b) j)).sub
    (contDiffAt_coordDeriv_z (h.1 i j) b)

private lemma contDiffAt_curvature_family {G : ℝ → MetricCoefficients} {t₀ : ℝ} {z₀ : Coordinates}
    (h : IsSmoothMetricFamilyAt G t₀ z₀) (a i j k : Fin 4) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coordinates => curvature (G p.1) p.2 a i j k) (t₀, z₀) := by
  unfold curvature
  refine ((contDiffAt_coordDeriv_z (contDiffAt_christoffel_family h a j k) i).sub
    (contDiffAt_coordDeriv_z (contDiffAt_christoffel_family h a i k) j)).add
    (ContDiffAt.sum fun b _ => ?_)
  exact ((contDiffAt_christoffel_family h a i b).mul (contDiffAt_christoffel_family h b j k)).sub
    ((contDiffAt_christoffel_family h a j b).mul (contDiffAt_christoffel_family h b i k))

private lemma contDiffAt_curvatureCovariant_family {G : ℝ → MetricCoefficients} {t₀ : ℝ} {z₀ : Coordinates}
    (h : IsSmoothMetricFamilyAt G t₀ z₀) (I : Fin 4 → Fin 4) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coordinates => curvatureCovariant (G p.1) p.2 I) (t₀, z₀) := by
  unfold curvatureCovariant
  exact ContDiffAt.sum fun a _ =>
    (h.1 a (I 3)).mul (contDiffAt_curvature_family h a (I 0) (I 1) (I 2))

private def pfaffianDensity (G : MetricCoefficients) (z : Coordinates) : ℝ :=
  pfaffianSum (fun i j k l => curvatureCovariant G z (vec4 i j k l)) / (4 * Real.sqrt (G z).det)

private lemma pfaffianDensity_eq_gaussBonnet_mul_sqrt {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) :
    pfaffianDensity G z = gaussBonnetDensity G z * Real.sqrt (G z).det := by
  unfold pfaffianDensity
  rw [pfaffianSum_eq_gaussBonnet h]
  have hsne : Real.sqrt (G z).det ≠ 0 := (Real.sqrt_pos.mpr h.det_pos).ne'
  have hsq : (G z).det = Real.sqrt (G z).det ^ 2 := (Real.sq_sqrt h.det_pos.le).symm
  generalize hs : Real.sqrt (G z).det = s at hsne hsq ⊢
  rw [hsq]; field_simp [hsne]

private def deltaChristoffel (G : ℝ → MetricCoefficients) (t : ℝ) (z : Coordinates) (p j a : Fin 4) : ℝ :=
  deriv (fun s => christoffel (G s) z p j a) t

private lemma contDiffAt_deltaChristoffel {G : ℝ → MetricCoefficients} {t₀ : ℝ} {z₀ : Coordinates}
    (h : IsSmoothMetricFamilyAt G t₀ z₀) (p j a : Fin 4) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Coordinates => deltaChristoffel G q.1 q.2 p j a) (t₀, z₀) :=
  contDiffAt_deriv_t (contDiffAt_christoffel_family h p j a)

private lemma deltaChristoffel_symm {G : ℝ → MetricCoefficients} {t₀ : ℝ} {z₀ : Coordinates}
    (h : IsSmoothMetricFamilyAt G t₀ z₀) (p j a : Fin 4) :
    deltaChristoffel G t₀ z₀ p j a = deltaChristoffel G t₀ z₀ p a j := by
  unfold deltaChristoffel
  refine Filter.EventuallyEq.deriv_eq ?_
  have hc : ContinuousAt (fun s : ℝ => (s, z₀)) t₀ := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hc.eventually h.eventually] with s hs
  exact christoffel_symm hs.at_t p j a

private def covDerivDeltaΓ (G : ℝ → MetricCoefficients) (t₀ : ℝ) (z₀ : Coordinates)
    (i p j a : Fin 4) : ℝ :=
  coordinateDerivative i (fun y => deltaChristoffel G t₀ y p j a) z₀
    + ∑ c : Fin 4, christoffel (G t₀) z₀ p i c * deltaChristoffel G t₀ z₀ c j a
    - ∑ c : Fin 4, christoffel (G t₀) z₀ c i j * deltaChristoffel G t₀ z₀ p c a
    - ∑ c : Fin 4, christoffel (G t₀) z₀ c i a * deltaChristoffel G t₀ z₀ p j c

/-- Palatini identity: `d/dt R^p_{i j a} = ∇_i (δΓ^p_{j a}) - ∇_j (δΓ^p_{i a})`. -/
private lemma palatini_identity {G : ℝ → MetricCoefficients} {t₀ : ℝ} {z₀ : Coordinates}
    (h : IsSmoothMetricFamilyAt G t₀ z₀) (p i j a : Fin 4) :
    HasDerivAt (fun s => curvature (G s) z₀ p i j a)
      (covDerivDeltaΓ G t₀ z₀ i p j a - covDerivDeltaΓ G t₀ z₀ j p i a) t₀ := by
  have hΓ_t : ∀ u v w : Fin 4,
      HasDerivAt (fun s => christoffel (G s) z₀ u v w) (deltaChristoffel G t₀ z₀ u v w) t₀ := by
    intro u v w
    have hcd := (contDiffAt_christoffel_family h u v w).comp t₀ (contDiffAt_id.prodMk contDiffAt_const)
    exact (hcd.differentiableAt (by simp)).hasDerivAt
  have hdΓ_t : ∀ u v w m : Fin 4,
      HasDerivAt (fun s => coordinateDerivative m (fun y => christoffel (G s) y u v w) z₀)
        (coordinateDerivative m (fun y => deltaChristoffel G t₀ y u v w) z₀) t₀ := by
    intro u v w m
    have hcd_f := contDiffAt_christoffel_family h u v w
    have hcd_m := (contDiffAt_coordDeriv_z hcd_f m).comp t₀ (contDiffAt_id.prodMk contDiffAt_const)
    have hda : HasDerivAt (fun s => coordinateDerivative m (fun y => christoffel (G s) y u v w) z₀)
        (deriv (fun s => coordinateDerivative m (fun y => christoffel (G s) y u v w) z₀) t₀) t₀ :=
      (hcd_m.differentiableAt (by simp)).hasDerivAt
    have hcm := deriv_coordDeriv_comm hcd_f m
    rwa [hcm] at hda
  have hsum : HasDerivAt
      (fun s => ∑ c : Fin 4, (christoffel (G s) z₀ p i c * christoffel (G s) z₀ c j a -
        christoffel (G s) z₀ p j c * christoffel (G s) z₀ c i a))
      (∑ c : Fin 4, ((deltaChristoffel G t₀ z₀ p i c * christoffel (G t₀) z₀ c j a +
          christoffel (G t₀) z₀ p i c * deltaChristoffel G t₀ z₀ c j a) -
        (deltaChristoffel G t₀ z₀ p j c * christoffel (G t₀) z₀ c i a +
          christoffel (G t₀) z₀ p j c * deltaChristoffel G t₀ z₀ c i a))) t₀ := by
    refine HasDerivAt.fun_sum fun c _ => ?_
    exact ((hΓ_t p i c).mul (hΓ_t c j a)).sub ((hΓ_t p j c).mul (hΓ_t c i a))
  have hfull := ((hdΓ_t p j a i).fun_sub (hdΓ_t p i a j)).fun_add hsum
  have heq_d : (coordinateDerivative i (fun y => deltaChristoffel G t₀ y p j a) z₀ -
      coordinateDerivative j (fun y => deltaChristoffel G t₀ y p i a) z₀ +
      ∑ c : Fin 4, ((deltaChristoffel G t₀ z₀ p i c * christoffel (G t₀) z₀ c j a +
          christoffel (G t₀) z₀ p i c * deltaChristoffel G t₀ z₀ c j a) -
        (deltaChristoffel G t₀ z₀ p j c * christoffel (G t₀) z₀ c i a +
          christoffel (G t₀) z₀ p j c * deltaChristoffel G t₀ z₀ c i a))) =
      covDerivDeltaΓ G t₀ z₀ i p j a - covDerivDeltaΓ G t₀ z₀ j p i a := by
    unfold covDerivDeltaΓ
    have hsym1 : ∀ c, christoffel (G t₀) z₀ c i j = christoffel (G t₀) z₀ c j i := fun c =>
      christoffel_symm h.at_t c i j
    have hsym2 : ∀ c, deltaChristoffel G t₀ z₀ p j c = deltaChristoffel G t₀ z₀ p c j := fun c =>
      deltaChristoffel_symm h p j c
    have hsym3 : ∀ c, deltaChristoffel G t₀ z₀ p i c = deltaChristoffel G t₀ z₀ p c i := fun c =>
      deltaChristoffel_symm h p i c
    simp only [hsym1, hsym2, hsym3, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hc1 : (∑ x : Fin 4, deltaChristoffel G t₀ z₀ p x i * christoffel (G t₀) z₀ x j a) =
        ∑ x : Fin 4, christoffel (G t₀) z₀ x j a * deltaChristoffel G t₀ z₀ p x i :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hc2 : (∑ x : Fin 4, deltaChristoffel G t₀ z₀ p x j * christoffel (G t₀) z₀ x i a) =
        ∑ x : Fin 4, christoffel (G t₀) z₀ x i a * deltaChristoffel G t₀ z₀ p x j :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hc1, hc2]; ring
  rwa [heq_d] at hfull

private def transgressionField (G : ℝ → MetricCoefficients) (t : ℝ) (z : Coordinates) (i : Fin 4) : ℝ :=
  (G t z).det⁻¹ * ∑ σ : Equiv.Perm (Fin 4),
    if σ 0 = i then
      ∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
        (∑ p : Fin 4, G t z p (τ 1) * deltaChristoffel G t z p (σ 1) (τ 0)) *
        curvatureCovariant (G t) z (vec4 (σ 2) (σ 3) (τ 2) (τ 3))
    else 0

private lemma contDiffAt_transgressionField {G : ℝ → MetricCoefficients} {t₀ : ℝ} {z₀ : Coordinates}
    (h : IsSmoothMetricFamilyAt G t₀ z₀) (i : Fin 4) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Coordinates => transgressionField G q.1 q.2 i) (t₀, z₀) := by
  unfold transgressionField
  refine ((contDiffAt_mat_det h.1).inv h.at_t.det_pos.ne').mul (ContDiffAt.sum fun σ _ => ?_)
  by_cases hσ : σ 0 = i
  · simp only [hσ, ↓reduceIte]
    refine ContDiffAt.sum fun τ _ => ?_
    refine ((contDiffAt_const.mul contDiffAt_const).mul (ContDiffAt.sum fun p _ =>
      (h.1 p (τ 1)).mul (contDiffAt_deltaChristoffel h p (σ 1) (τ 0)))).mul
      (contDiffAt_curvatureCovariant_family h _)
  · simp only [hσ, ↓reduceIte]; exact contDiffAt_const

/-- The 4D Gauss-Bonnet variational divergence identity:
    `d/dt (pfaffianDensity (G t) z₀) = ∑ i, ∂_i (√(det G) * transgressionField G t₀ z i)`. -/
private def variationalCore (G : ℝ → MetricCoefficients) (t₀ : ℝ) (z₀ : Coordinates) : ℝ :=
  (Real.sqrt (G t₀ z₀).det)⁻¹ *
    ∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
      (∑ p : Fin 4, G t₀ z₀ p (τ 1) * covDerivDeltaΓ G t₀ z₀ (σ 0) p (σ 1) (τ 0)) *
      curvatureCovariant (G t₀) z₀ (vec4 (σ 2) (σ 3) (τ 2) (τ 3))

private lemma pfaffianDensity_hasDerivAt_core {G : ℝ → MetricCoefficients}
    {t₀ : ℝ} {z₀ : Coordinates} (h : IsSmoothMetricFamilyAt G t₀ z₀) :
    HasDerivAt (fun s => pfaffianDensity (G s) z₀) (variationalCore G t₀ z₀) t₀ := by
  let G₀ := G t₀ z₀
  let det₀ := G₀.det
  have hdet_pos : 0 < det₀ := h.at_t.det_pos
  have hsq_pos : 0 < Real.sqrt det₀ := Real.sqrt_pos.mpr hdet_pos
  let R₀ (i j k l : Fin 4) := curvatureCovariant (G t₀) z₀ (vec4 i j k l)
  let H : Matrix (Fin 4) (Fin 4) ℝ := fun a b => deriv (fun s => G s z₀ a b) t₀
  let Core : ℝ := variationalCore G t₀ z₀
  have hLHS : HasDerivAt (fun s => pfaffianDensity (G s) z₀) Core t₀ := by
    have hG_t : ∀ a b : Fin 4, HasDerivAt (fun s => G s z₀ a b) (H a b) t₀ := fun a b => by
      have hcd : ContDiffAt ℝ ∞ (fun s => G s z₀ a b) t₀ :=
        (h.1 a b).comp t₀ (contDiffAt_id.prodMk (contDiffAt_const (c := z₀)))
      exact (hcd.differentiableAt (by simp)).hasDerivAt
    have hdet_d := hasDerivAt_mat_det hG_t hdet_pos.ne'
    have hinv_sq_d : HasDerivAt (fun s => (4 * Real.sqrt (G s z₀).det)⁻¹)
        (-(1 / 8 : ℝ) * (Real.sqrt det₀)⁻¹ * (∑ a : Fin 4, ∑ b : Fin 4, G₀⁻¹ a b * H b a)) t₀ := by
      have hsq1 : HasDerivAt (fun s => Real.sqrt (G s z₀).det)
          ((1 / (2 * Real.sqrt det₀)) * (det₀ * ∑ a : Fin 4, ∑ b : Fin 4, G₀⁻¹ a b * H b a)) t₀ :=
        (Real.hasDerivAt_sqrt hdet_pos.ne').comp t₀ hdet_d
      have h4 : HasDerivAt (fun s => 4 * Real.sqrt (G s z₀).det)
          (4 * ((1 / (2 * Real.sqrt det₀)) * (det₀ * ∑ a : Fin 4, ∑ b : Fin 4, G₀⁻¹ a b * H b a))) t₀ :=
        hsq1.const_mul 4
      have hinv := h4.inv (by positivity)
      have hval : -(1 / 8 : ℝ) * (Real.sqrt det₀)⁻¹ * (∑ a : Fin 4, ∑ b : Fin 4, G₀⁻¹ a b * H b a) =
          -(4 * (1 / (2 * Real.sqrt det₀) * (det₀ * ∑ a : Fin 4, ∑ b : Fin 4, G₀⁻¹ a b * H b a))) /
            (4 * Real.sqrt det₀) ^ 2 := by
        have hsq_eq : det₀ = (Real.sqrt det₀) ^ 2 := (Real.sq_sqrt hdet_pos.le).symm
        generalize hs : Real.sqrt det₀ = s at hsq_pos hsq_eq ⊢
        rw [hsq_eq]; field_simp [hsq_pos.ne']; ring
      rw [hval]; exact hinv
    have hRcov_d : ∀ i j a b : Fin 4,
        HasDerivAt (fun s => curvatureCovariant (G s) z₀ (vec4 i j a b))
          ((∑ q : Fin 4, (H * G₀⁻¹) b q * R₀ i j a q) +
           ∑ p : Fin 4, G₀ p b * (covDerivDeltaΓ G t₀ z₀ i p j a - covDerivDeltaΓ G t₀ z₀ j p i a)) t₀ := by
      intro i j a b
      have h1 : HasDerivAt (fun s => curvatureCovariant (G s) z₀ (vec4 i j a b))
          (∑ p : Fin 4, (H p b * curvature (G t₀) z₀ p i j a +
            G₀ p b * (covDerivDeltaΓ G t₀ z₀ i p j a - covDerivDeltaΓ G t₀ z₀ j p i a))) t₀ := by
        unfold curvatureCovariant
        simp only [vec4]
        refine HasDerivAt.fun_sum fun p _ => (hG_t p b).fun_mul (palatini_identity h p i j a)
      convert h1 using 1
      rw [Finset.sum_add_distrib]
      congr 1
      -- Show `∑ q, (H * G₀⁻¹) b q * R₀ i j a q = ∑ p, H p b * curvature (G t₀) z₀ p i j a`!
      have hHsym : ∀ r c, H r c = H c r := by
        intro r c
        have hev : (fun s => G s z₀ r c) =ᶠ[𝓝 t₀] fun s => G s z₀ c r := by
          have hc : ContinuousAt (fun s : ℝ => (s, z₀)) t₀ := continuousAt_id.prodMk continuousAt_const
          filter_upwards [hc.eventually h.2.1] with s hs; exact hs.1.apply c r
        exact hev.deriv_eq
      have hGinvG : ∀ p q, ∑ c : Fin 4, G₀⁻¹ c p * G₀ c q = (1 : Matrix (Fin 4) (Fin 4) ℝ) p q := by
        intro p q
        have hi := Matrix.nonsing_inv_mul G₀ (isUnit_iff_ne_zero.mpr hdet_pos.ne')
        have h1' := congrFun (congrFun hi p) q
        simp only [Matrix.mul_apply] at h1'
        rw [← h1']
        refine Finset.sum_congr rfl fun c _ => by rw [h.at_t.inv_symm.apply c p]
      have hLHS_r : (∑ q : Fin 4, (H * G₀⁻¹) b q * R₀ i j a q) =
          ∑ q : Fin 4, ∑ c : Fin 4, ∑ p : Fin 4, H b c * G₀⁻¹ c q * (G₀ p q * curvature (G t₀) z₀ p i j a) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Matrix.mul_apply, R₀, curvatureCovariant, vec4, G₀]
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
      rw [hLHS_r]
      calc (∑ q : Fin 4, ∑ c : Fin 4, ∑ p : Fin 4, H b c * G₀⁻¹ c q * (G₀ p q * curvature (G t₀) z₀ p i j a))
          = ∑ p : Fin 4, ∑ c : Fin 4, (∑ q : Fin 4, G₀⁻¹ c q * G₀ q p) * (H b c * curvature (G t₀) z₀ p i j a) := by
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => by rw [show G₀ p q = G₀ q p from h.at_t.symm.apply q p]; ring
        _ = ∑ p : Fin 4, H p b * curvature (G t₀) z₀ p i j a := by
            have hi := Matrix.nonsing_inv_mul G₀ (isUnit_iff_ne_zero.mpr hdet_pos.ne')
            have hdel : ∀ c p, ∑ q : Fin 4, G₀⁻¹ c q * G₀ q p = (1 : Matrix (Fin 4) (Fin 4) ℝ) c p :=
              fun c p => by simpa [Matrix.mul_apply] using congrFun (congrFun hi c) p
            simp_rw [hdel]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single p]
            · simp [Matrix.one_apply_eq, hHsym p b]
            · intro c _ hcp; simp [Matrix.one_apply_ne hcp]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
    -- Differentiate `pfaffianSum` and use symmetry `(σ0,σ1,τ0,τ1) ↔ (σ2,σ3,τ2,τ3)`!
    let dR (i j a b : Fin 4) : ℝ :=
      (∑ q : Fin 4, (H * G₀⁻¹) b q * R₀ i j a q) +
      ∑ p : Fin 4, G₀ p b * (covDerivDeltaΓ G t₀ z₀ i p j a - covDerivDeltaΓ G t₀ z₀ j p i a)
    have hpf_d : HasDerivAt (fun s => pfaffianSum (fun i j k l => curvatureCovariant (G s) z₀ (vec4 i j k l)))
        (2 * ∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
          dR (σ 0) (σ 1) (τ 0) (τ 1) * R₀ (σ 2) (σ 3) (τ 2) (τ 3)) t₀ := by
      have hraw : HasDerivAt (fun s => pfaffianSum (fun i j k l => curvatureCovariant (G s) z₀ (vec4 i j k l)))
          (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
              (dR (σ 0) (σ 1) (τ 0) (τ 1) * R₀ (σ 2) (σ 3) (τ 2) (τ 3) +
               R₀ (σ 0) (σ 1) (τ 0) (τ 1) * dR (σ 2) (σ 3) (τ 2) (τ 3))) t₀ := by
        unfold pfaffianSum
        refine HasDerivAt.fun_sum fun σ _ => HasDerivAt.fun_sum fun τ _ => ?_
        have hmul := ((hRcov_d (σ 0) (σ 1) (τ 0) (τ 1)).fun_mul (hRcov_d (σ 2) (σ 3) (τ 2) (τ 3))).const_mul
          ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ))
        convert hmul using 1
        · ext s; ring
        · dsimp only [dR, R₀]; ring
      convert hraw using 1
      have hswap_pair :
          (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
              R₀ (σ 0) (σ 1) (τ 0) (τ 1) * dR (σ 2) (σ 3) (τ 2) (τ 3)) =
          ∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
              dR (σ 0) (σ 1) (τ 0) (τ 1) * R₀ (σ 2) (σ 3) (τ 2) (τ 3) := by
        let p : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3
        have hp_sign : ∀ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign (ρ * p) : ℝ) = (Equiv.Perm.sign ρ : ℝ) := fun ρ => by
          rw [map_mul, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; simp
        have hp0 : ∀ ρ : Equiv.Perm (Fin 4), (ρ * p) 0 = ρ 2 := fun ρ => by
          simp [Equiv.Perm.mul_apply, show p 0 = 2 by decide]
        have hp1 : ∀ ρ : Equiv.Perm (Fin 4), (ρ * p) 1 = ρ 3 := fun ρ => by
          simp [Equiv.Perm.mul_apply, show p 1 = 3 by decide]
        have hp2 : ∀ ρ : Equiv.Perm (Fin 4), (ρ * p) 2 = ρ 0 := fun ρ => by
          simp [Equiv.Perm.mul_apply, show p 2 = 0 by decide]
        have hp3 : ∀ ρ : Equiv.Perm (Fin 4), (ρ * p) 3 = ρ 1 := fun ρ => by
          simp [Equiv.Perm.mul_apply, show p 3 = 1 by decide]
        refine Fintype.sum_equiv (Equiv.mulRight p) _ _ fun σ => ?_
        refine Fintype.sum_equiv (Equiv.mulRight p) _ _ fun τ => ?_
        change (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * R₀ (σ 0) (σ 1) (τ 0) (τ 1) * dR (σ 2) (σ 3) (τ 2) (τ 3) =
          (Equiv.Perm.sign (σ * p) : ℝ) * (Equiv.Perm.sign (τ * p) : ℝ) *
            dR ((σ * p) 0) ((σ * p) 1) ((τ * p) 0) ((τ * p) 1) * R₀ ((σ * p) 2) ((σ * p) 3) ((τ * p) 2) ((τ * p) 3)
        rw [hp_sign, hp_sign, hp0, hp1, hp2, hp3, hp0, hp1, hp2, hp3]; ring
      have hsplit : (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
            (dR (σ 0) (σ 1) (τ 0) (τ 1) * R₀ (σ 2) (σ 3) (τ 2) (τ 3) +
             R₀ (σ 0) (σ 1) (τ 0) (τ 1) * dR (σ 2) (σ 3) (τ 2) (τ 3))) =
          (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
              dR (σ 0) (σ 1) (τ 0) (τ 1) * R₀ (σ 2) (σ 3) (τ 2) (τ 3)) +
          (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
              R₀ (σ 0) (σ 1) (τ 0) (τ 1) * dR (σ 2) (σ 3) (τ 2) (τ 3)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]; congr 1 <;>
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
      rw [hsplit, hswap_pair]; ring
    -- Apply Schouten to cancel the `H` term against `hinv_sq_d`, and simplify the Palatini term to `Core`!
    have hprod := hpf_d.fun_mul hinv_sq_d
    have hrew_pf : (fun s => pfaffianDensity (G s) z₀) =
        fun s => pfaffianSum (fun i j k l => curvatureCovariant (G s) z₀ (vec4 i j k l)) *
          (4 * Real.sqrt (G s z₀).det)⁻¹ := by
      ext s; simp [pfaffianDensity, div_eq_mul_inv]
    rw [hrew_pf]
    suffices hCore_eq : Core =
        (4 * Real.sqrt det₀)⁻¹ * (2 *
          ∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * dR (σ 0) (σ 1) (τ 0) (τ 1) *
              R₀ (σ 2) (σ 3) (τ 2) (τ 3)) +
        pfaffianSum R₀ * (-(1 / 8 : ℝ) * (Real.sqrt det₀)⁻¹ * ∑ a : Fin 4, ∑ b : Fin 4, G₀⁻¹ a b * H b a) by
      have hcomm_eq : Core =
          (2 * ∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * dR (σ 0) (σ 1) (τ 0) (τ 1) *
              R₀ (σ 2) (σ 3) (τ 2) (τ 3)) * (4 * Real.sqrt det₀)⁻¹ +
          pfaffianSum R₀ * (-(1 / 8 : ℝ) * (Real.sqrt det₀)⁻¹ * ∑ a : Fin 4, ∑ b : Fin 4, G₀⁻¹ a b * H b a) := by
        rw [hCore_eq]; ring
      rw [hcomm_eq]; exact hprod
    -- Split `dR` into `H`-part and `δΓ`-part!
    have hH_cancel :
        (2 * ∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
            (∑ q : Fin 4, (H * G₀⁻¹) (τ 1) q * R₀ (σ 0) (σ 1) (τ 0) q) *
            R₀ (σ 2) (σ 3) (τ 2) (τ 3)) * (4 * Real.sqrt det₀)⁻¹ +
        pfaffianSum R₀ * (-(1 / 8 : ℝ) * (Real.sqrt det₀)⁻¹ *
          ∑ a : Fin 4, ∑ b : Fin 4, G₀⁻¹ a b * H b a) = 0 := by
      -- Apply `permSum4_schouten_symm` to `M = H * G₀⁻¹` and `T a b c d = ∑ σ, σ.sign * R₀(σ0,σ1,a,b) * R₀(σ2,σ3,c,d)`!
      let T (a b c d : Fin 4) : ℝ :=
        ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * R₀ (σ 0) (σ 1) a b * R₀ (σ 2) (σ 3) c d
      have hT1 : ∀ a b c d, T a b c d = -T b a c d := fun a b c d => by
        simp only [T, R₀, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun σ _ => by rw [curvatureCovariant_antisymm_kl h.at_t (σ 0) (σ 1) a b]; ring
      have hT2 : ∀ a b c d, T a b c d = -T a b d c := fun a b c d => by
        simp only [T, R₀, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun σ _ => by rw [curvatureCovariant_antisymm_kl h.at_t (σ 2) (σ 3) c d]; ring
      have hT3 : ∀ a b c d, T a b c d = T c d a b := by
        intro a b c d
        let p : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3
        refine Fintype.sum_equiv (Equiv.mulRight p) _ _ fun σ => ?_
        have hs : (Equiv.Perm.sign (σ * p) : ℝ) = (Equiv.Perm.sign σ : ℝ) := by
          rw [map_mul, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; simp
        change (Equiv.Perm.sign σ : ℝ) * R₀ (σ 0) (σ 1) a b * R₀ (σ 2) (σ 3) c d =
          (Equiv.Perm.sign (σ * p) : ℝ) * R₀ ((σ * p) 0) ((σ * p) 1) c d * R₀ ((σ * p) 2) ((σ * p) 3) a b
        rw [hs, show (σ * p) 0 = σ 2 by simp [Equiv.Perm.mul_apply, show p 0 = 2 by decide],
            show (σ * p) 1 = σ 3 by simp [Equiv.Perm.mul_apply, show p 1 = 3 by decide],
            show (σ * p) 2 = σ 0 by simp [Equiv.Perm.mul_apply, show p 2 = 0 by decide],
            show (σ * p) 3 = σ 1 by simp [Equiv.Perm.mul_apply, show p 3 = 1 by decide]]; ring
      have hsch := permSum4_schouten_symm (H * G₀⁻¹) T hT1 hT2 hT3
      -- Notice `∑ τ, τ.sign * ∑ q, (H * G₀⁻¹) (τ 1) q * T (τ 0) q (τ 2) (τ 3)` equals slot 0 by `swap 0 1`!
      have hslot1 : (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
            (∑ q : Fin 4, (H * G₀⁻¹) (τ 1) q * R₀ (σ 0) (σ 1) (τ 0) q) *
            R₀ (σ 2) (σ 3) (τ 2) (τ 3)) =
          ∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ : ℝ) *
            ∑ q : Fin 4, (H * G₀⁻¹) (τ 0) q * T q (τ 1) (τ 2) (τ 3) := by
        have hsw_σ : (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
              (∑ q : Fin 4, (H * G₀⁻¹) (τ 1) q * R₀ (σ 0) (σ 1) (τ 0) q) *
              R₀ (σ 2) (σ 3) (τ 2) (τ 3)) =
            ∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ : ℝ) *
              ∑ q : Fin 4, (H * G₀⁻¹) (τ 1) q * T (τ 0) q (τ 2) (τ 3) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ => ?_
          simp only [T, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun σ _ => by ring
        rw [hsw_σ]
        refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (0 : Fin 4) 1)) _ _ fun τ => ?_
        have hs : (Equiv.Perm.sign (τ * Equiv.swap (0 : Fin 4) 1) : ℝ) = -(Equiv.Perm.sign τ : ℝ) := by
          rw [map_mul, Equiv.Perm.sign_swap (by decide)]; simp
        change (Equiv.Perm.sign τ : ℝ) * ∑ q, (H * G₀⁻¹) (τ 1) q * T (τ 0) q (τ 2) (τ 3) =
          (Equiv.Perm.sign (τ * Equiv.swap (0 : Fin 4) 1) : ℝ) *
            ∑ q, (H * G₀⁻¹) ((τ * Equiv.swap (0 : Fin 4) 1) 0) q *
              T q ((τ * Equiv.swap (0 : Fin 4) 1) 1) ((τ * Equiv.swap (0 : Fin 4) 1) 2) ((τ * Equiv.swap (0 : Fin 4) 1) 3)
        rw [hs, show (τ * Equiv.swap (0 : Fin 4) 1) 0 = τ 1 by simp [Equiv.Perm.mul_apply],
            show (τ * Equiv.swap (0 : Fin 4) 1) 1 = τ 0 by simp [Equiv.Perm.mul_apply],
            show (τ * Equiv.swap (0 : Fin 4) 1) 2 = τ 2 by simp [Equiv.Perm.mul_apply, show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide],
            show (τ * Equiv.swap (0 : Fin 4) 1) 3 = τ 3 by simp [Equiv.Perm.mul_apply, show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide],
            neg_mul]
        rw [← mul_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun q _ => by rw [hT1 (τ 0) q (τ 2) (τ 3)]; ring
      have hpf_T : permSum4 T = pfaffianSum R₀ := by
        unfold permSum4 pfaffianSum
        simp only [T, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
      have htr : (H * G₀⁻¹).trace = ∑ a : Fin 4, ∑ b : Fin 4, G₀⁻¹ a b * H b a := by
        rw [Matrix.trace_mul_comm]
        simp [Matrix.trace, Matrix.mul_apply]
      rw [hslot1]
      rw [hpf_T, htr] at hsch
      have h4inv : (4 * Real.sqrt det₀)⁻¹ = (1 / 4 : ℝ) * (Real.sqrt det₀)⁻¹ := by
        rw [mul_inv]; norm_num
      rw [h4inv]
      linarith [congrArg (fun x => x * ((1 / 8 : ℝ) * (Real.sqrt det₀)⁻¹)) hsch]
    have hδΓ_part :
        (2 * ∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
            (∑ p : Fin 4, G₀ p (τ 1) * (covDerivDeltaΓ G t₀ z₀ (σ 0) p (σ 1) (τ 0) -
              covDerivDeltaΓ G t₀ z₀ (σ 1) p (σ 0) (τ 0))) *
            R₀ (σ 2) (σ 3) (τ 2) (τ 3)) * (4 * Real.sqrt det₀)⁻¹ = Core := by
      have hswap01 :
          (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
              (∑ p : Fin 4, G₀ p (τ 1) * covDerivDeltaΓ G t₀ z₀ (σ 1) p (σ 0) (τ 0)) *
              R₀ (σ 2) (σ 3) (τ 2) (τ 3)) =
          -(∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
              (∑ p : Fin 4, G₀ p (τ 1) * covDerivDeltaΓ G t₀ z₀ (σ 0) p (σ 1) (τ 0)) *
              R₀ (σ 2) (σ 3) (τ 2) (τ 3)) := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (0 : Fin 4) 1)) _ _ fun σ => ?_
        have hs : (Equiv.Perm.sign (σ * Equiv.swap (0 : Fin 4) 1) : ℝ) = -(Equiv.Perm.sign σ : ℝ) := by
          rw [map_mul, Equiv.Perm.sign_swap (by decide)]; simp
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun τ _ => ?_
        change (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
            (∑ p, G₀ p (τ 1) * covDerivDeltaΓ G t₀ z₀ (σ 1) p (σ 0) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) (τ 3) =
          -((Equiv.Perm.sign (σ * Equiv.swap (0 : Fin 4) 1) : ℝ) * (Equiv.Perm.sign τ : ℝ) *
            (∑ p, G₀ p (τ 1) * covDerivDeltaΓ G t₀ z₀ ((σ * Equiv.swap (0 : Fin 4) 1) 0) p ((σ * Equiv.swap (0 : Fin 4) 1) 1) (τ 0)) *
            R₀ ((σ * Equiv.swap (0 : Fin 4) 1) 2) ((σ * Equiv.swap (0 : Fin 4) 1) 3) (τ 2) (τ 3))
        rw [hs, show (σ * Equiv.swap (0 : Fin 4) 1) 0 = σ 1 by simp [Equiv.Perm.mul_apply],
            show (σ * Equiv.swap (0 : Fin 4) 1) 1 = σ 0 by simp [Equiv.Perm.mul_apply],
            show (σ * Equiv.swap (0 : Fin 4) 1) 2 = σ 2 by simp [Equiv.Perm.mul_apply, show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide],
            show (σ * Equiv.swap (0 : Fin 4) 1) 3 = σ 3 by simp [Equiv.Perm.mul_apply, show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide]]
        ring
      have hsplit :
          (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
              (∑ p : Fin 4, G₀ p (τ 1) * (covDerivDeltaΓ G t₀ z₀ (σ 0) p (σ 1) (τ 0) -
                covDerivDeltaΓ G t₀ z₀ (σ 1) p (σ 0) (τ 0))) *
              R₀ (σ 2) (σ 3) (τ 2) (τ 3)) =
          (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
              (∑ p : Fin 4, G₀ p (τ 1) * covDerivDeltaΓ G t₀ z₀ (σ 0) p (σ 1) (τ 0)) *
              R₀ (σ 2) (σ 3) (τ 2) (τ 3)) -
          (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
              (∑ p : Fin 4, G₀ p (τ 1) * covDerivDeltaΓ G t₀ z₀ (σ 1) p (σ 0) (τ 0)) *
              R₀ (σ 2) (σ 3) (τ 2) (τ 3)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun τ _ => ?_
        have hsubp : (∑ p : Fin 4, G₀ p (τ 1) * (covDerivDeltaΓ G t₀ z₀ (σ 0) p (σ 1) (τ 0) -
              covDerivDeltaΓ G t₀ z₀ (σ 1) p (σ 0) (τ 0))) =
            (∑ p : Fin 4, G₀ p (τ 1) * covDerivDeltaΓ G t₀ z₀ (σ 0) p (σ 1) (τ 0)) -
            (∑ p : Fin 4, G₀ p (τ 1) * covDerivDeltaΓ G t₀ z₀ (σ 1) p (σ 0) (τ 0)) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => by ring
        rw [hsubp]; ring
      rw [hsplit, hswap01]
      dsimp only [Core, variationalCore]
      rw [mul_inv]; ring
    have hdR_split :
        (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * dR (σ 0) (σ 1) (τ 0) (τ 1) *
            R₀ (σ 2) (σ 3) (τ 2) (τ 3)) =
        (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
            (∑ q : Fin 4, (H * G₀⁻¹) (τ 1) q * R₀ (σ 0) (σ 1) (τ 0) q) *
            R₀ (σ 2) (σ 3) (τ 2) (τ 3)) +
        (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
            (∑ p : Fin 4, G₀ p (τ 1) * (covDerivDeltaΓ G t₀ z₀ (σ 0) p (σ 1) (τ 0) -
              covDerivDeltaΓ G t₀ z₀ (σ 1) p (σ 0) (τ 0))) *
            R₀ (σ 2) (σ 3) (τ 2) (τ 3)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun τ _ => by dsimp only [dR]; ring
    have heq_main : Core =
        (4 * Real.sqrt det₀)⁻¹ * (2 *
          ∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * dR (σ 0) (σ 1) (τ 0) (τ 1) *
              R₀ (σ 2) (σ 3) (τ 2) (τ 3)) +
        pfaffianSum R₀ * (-(1 / 8 : ℝ) * (Real.sqrt det₀)⁻¹ * ∑ a : Fin 4, ∑ b : Fin 4, G₀⁻¹ a b * H b a) := by
      rw [hdR_split]; linarith
    exact heq_main
  exact hLHS

private lemma transgression_div_eq_core {G : ℝ → MetricCoefficients}
    {t₀ : ℝ} {z₀ : Coordinates} (h : IsSmoothMetricFamilyAt G t₀ z₀) :
    (∑ i : Fin 4, coordinateDerivative i
      (fun z => Real.sqrt (G t₀ z).det * transgressionField G t₀ z i) z₀) =
    variationalCore G t₀ z₀ := by
  let G₀ := G t₀ z₀
  let det₀ := G₀.det
  have hdet_pos : 0 < det₀ := h.at_t.det_pos
  have hsq_pos : 0 < Real.sqrt det₀ := Real.sqrt_pos.mpr hdet_pos
  let R₀ (i j k l : Fin 4) : ℝ := curvatureCovariant (G t₀) z₀ (vec4 i j k l)
  let Γ₀ (a i j : Fin 4) : ℝ := christoffel (G t₀) z₀ a i j
  let δΓ (p j a : Fin 4) : ℝ := deltaChristoffel G t₀ z₀ p j a
  let Core : ℝ := variationalCore G t₀ z₀
  have hRHS : (∑ i : Fin 4, coordinateDerivative i
      (fun z => Real.sqrt (G t₀ z).det * transgressionField G t₀ z i) z₀) = Core := by
    -- Simplify `√(det G) * (det G)⁻¹ = (√(det G))⁻¹` near `z₀`!
    have hV_ev : ∀ i : Fin 4, (fun z => Real.sqrt (G t₀ z).det * transgressionField G t₀ z i) =ᶠ[𝓝 z₀]
        fun z => ∑ σ : Equiv.Perm (Fin 4),
          if σ 0 = i then
            (Real.sqrt (G t₀ z).det)⁻¹ *
              ∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
                (∑ p : Fin 4, G t₀ z p (τ 1) * deltaChristoffel G t₀ z p (σ 1) (τ 0)) *
                curvatureCovariant (G t₀) z (vec4 (σ 2) (σ 3) (τ 2) (τ 3))
          else 0 := by
      intro i
      filter_upwards [h.at_t.eventually] with z hz
      unfold transgressionField
      have hdp : 0 < (G t₀ z).det := hz.det_pos
      have hsq : Real.sqrt (G t₀ z).det * (G t₀ z).det⁻¹ = (Real.sqrt (G t₀ z).det)⁻¹ := by
        have hne : Real.sqrt (G t₀ z).det ≠ 0 := (Real.sqrt_pos.mpr hdp).ne'
        have h1 : (G t₀ z).det = Real.sqrt (G t₀ z).det ^ 2 := (Real.sq_sqrt hdp.le).symm
        generalize hs : Real.sqrt (G t₀ z).det = s at hne h1 ⊢
        rw [h1]; field_simp [hne]
      rw [← mul_assoc, hsq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
    have hdiff_t : ∀ (σ τ : Equiv.Perm (Fin 4)),
        DifferentiableAt ℝ (fun z => (Real.sqrt (G t₀ z).det)⁻¹ *
          ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
            (∑ p : Fin 4, G t₀ z p (τ 1) * deltaChristoffel G t₀ z p (σ 1) (τ 0)) *
            curvatureCovariant (G t₀) z (vec4 (σ 2) (σ 3) (τ 2) (τ 3)))) z₀ := by
      intro σ τ
      have hsq_d : DifferentiableAt ℝ (fun z => (Real.sqrt (G t₀ z).det)⁻¹) z₀ :=
        (((differentiableAt_mat_det (fun a b => (h.at_t.1 a b).differentiableAt (by simp))).sqrt hdet_pos.ne').inv hsq_pos.ne')
      have hP_d : DifferentiableAt ℝ (fun z => ∑ p : Fin 4, G t₀ z p (τ 1) * deltaChristoffel G t₀ z p (σ 1) (τ 0)) z₀ :=
        DifferentiableAt.fun_sum fun p _ => ((h.at_t.1 p (τ 1)).differentiableAt (by simp)).mul
          (((contDiffAt_deltaChristoffel h p (σ 1) (τ 0)).comp z₀ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
      have hR_d : DifferentiableAt ℝ (fun z => curvatureCovariant (G t₀) z (vec4 (σ 2) (σ 3) (τ 2) (τ 3))) z₀ :=
        (contDiffAt_curvatureCovariant h.at_t _).differentiableAt (by simp)
      exact hsq_d.mul (((differentiableAt_const _).mul hP_d).mul hR_d)
    have hsum_i : (∑ i : Fin 4, coordinateDerivative i
        (fun z => Real.sqrt (G t₀ z).det * transgressionField G t₀ z i) z₀) =
        ∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
          coordinateDerivative (σ 0) (fun z => (Real.sqrt (G t₀ z).det)⁻¹ *
            ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
              (∑ p : Fin 4, G t₀ z p (τ 1) * deltaChristoffel G t₀ z p (σ 1) (τ 0)) *
              curvatureCovariant (G t₀) z (vec4 (σ 2) (σ 3) (τ 2) (τ 3)))) z₀ := by
      have hi : ∀ i : Fin 4, coordinateDerivative i
          (fun z => Real.sqrt (G t₀ z).det * transgressionField G t₀ z i) z₀ =
          ∑ σ : Equiv.Perm (Fin 4), if σ 0 = i then
            ∑ τ : Equiv.Perm (Fin 4), coordinateDerivative i
              (fun z => (Real.sqrt (G t₀ z).det)⁻¹ *
                ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
                  (∑ p : Fin 4, G t₀ z p (τ 1) * deltaChristoffel G t₀ z p (σ 1) (τ 0)) *
                  curvatureCovariant (G t₀) z (vec4 (σ 2) (σ 3) (τ 2) (τ 3)))) z₀ else 0 := by
        intro i
        rw [coordDeriv_congr (hV_ev i)]
        have hstep : (fun z => ∑ σ : Equiv.Perm (Fin 4), if σ 0 = i then
            (Real.sqrt (G t₀ z).det)⁻¹ * ∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
              (∑ p : Fin 4, G t₀ z p (τ 1) * deltaChristoffel G t₀ z p (σ 1) (τ 0)) *
              curvatureCovariant (G t₀) z (vec4 (σ 2) (σ 3) (τ 2) (τ 3)) else 0) =
            fun z => ∑ σ : Equiv.Perm (Fin 4), if σ 0 = i then
              ∑ τ : Equiv.Perm (Fin 4), (Real.sqrt (G t₀ z).det)⁻¹ *
                ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
                  (∑ p : Fin 4, G t₀ z p (τ 1) * deltaChristoffel G t₀ z p (σ 1) (τ 0)) *
                  curvatureCovariant (G t₀) z (vec4 (σ 2) (σ 3) (τ 2) (τ 3))) else 0 := by
          ext z; refine Finset.sum_congr rfl fun σ _ => ?_
          by_cases hσ : σ 0 = i <;> simp [hσ, Finset.mul_sum]
        rw [hstep, coordDeriv_sum Finset.univ (fun σ _ => by
          by_cases hσ : σ 0 = i
          · simp only [hσ, ↓reduceIte]; exact DifferentiableAt.fun_sum fun τ _ => hdiff_t σ τ
          · simp only [hσ, ↓reduceIte]; exact differentiableAt_const 0)]
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hσ : σ 0 = i
        · simp only [hσ, ↓reduceIte]
          exact coordDeriv_sum Finset.univ (fun τ _ => hdiff_t σ τ)
        · simp only [hσ, ↓reduceIte]; exact coordDeriv_const i 0 z₀
      simp_rw [hi]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_eq_single (σ 0)]
      · simp
      · intro i _ hi'; simp [Ne.symm hi']
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    rw [hsum_i]
    -- Expand `∂_{σ 0}` of each `(σ, τ)` summand using `coordDeriv_inv_sqrt_det`, `christoffel_trace`, `metric_compat`, `covDerivDeltaΓ`, `covDerivR`!
    have hexp_term : ∀ σ τ : Equiv.Perm (Fin 4),
        coordinateDerivative (σ 0) (fun z => (Real.sqrt (G t₀ z).det)⁻¹ *
          ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
            (∑ p : Fin 4, G t₀ z p (τ 1) * deltaChristoffel G t₀ z p (σ 1) (τ 0)) *
            curvatureCovariant (G t₀) z (vec4 (σ 2) (σ 3) (τ 2) (τ 3)))) z₀ =
        (Real.sqrt det₀)⁻¹ * (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
          ( (∑ p : Fin 4, G₀ p (τ 1) * covDerivDeltaΓ G t₀ z₀ (σ 0) p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) (τ 3)
          + (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * covDerivR (G t₀) z₀ (σ 0) (σ 2) (σ 3) (τ 2) (τ 3)
          + (∑ c : Fin 4, Γ₀ c (σ 0) (σ 1) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p c (τ 0))) * R₀ (σ 2) (σ 3) (τ 2) (τ 3)
          + (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) *
              (∑ q : Fin 4, Γ₀ q (σ 0) (σ 2) * R₀ q (σ 3) (τ 2) (τ 3) +
               ∑ q : Fin 4, Γ₀ q (σ 0) (σ 3) * R₀ (σ 2) q (τ 2) (τ 3))
          + ( (∑ q : Fin 4, Γ₀ q (σ 0) (τ 0) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) q) * R₀ (σ 2) (σ 3) (τ 2) (τ 3))
            + (∑ q : Fin 4, Γ₀ q (σ 0) (τ 1) * (∑ p : Fin 4, G₀ p q * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) (τ 3))
            + (∑ q : Fin 4, Γ₀ q (σ 0) (τ 2) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) q (τ 3))
            + (∑ q : Fin 4, Γ₀ q (σ 0) (τ 3) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) q)
            - (∑ c : Fin 4, Γ₀ c (σ 0) c) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) (τ 3) ) ) := by
      intro σ τ
      have hsq_d : DifferentiableAt ℝ (fun z => (Real.sqrt (G t₀ z).det)⁻¹) z₀ :=
        (((differentiableAt_mat_det (fun a b => (h.at_t.1 a b).differentiableAt (by simp))).sqrt hdet_pos.ne').inv hsq_pos.ne')
      have hP_d : DifferentiableAt ℝ (fun z => ∑ p : Fin 4, G t₀ z p (τ 1) * deltaChristoffel G t₀ z p (σ 1) (τ 0)) z₀ :=
        DifferentiableAt.fun_sum fun p _ => ((h.at_t.1 p (τ 1)).differentiableAt (by simp)).fun_mul
          (((contDiffAt_deltaChristoffel h p (σ 1) (τ 0)).comp z₀ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
      have hR_d : DifferentiableAt ℝ (fun z => curvatureCovariant (G t₀) z (vec4 (σ 2) (σ 3) (τ 2) (τ 3))) z₀ :=
        (contDiffAt_curvatureCovariant h.at_t _).differentiableAt (by simp)
      have hcP_d : DifferentiableAt ℝ (fun z => ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
          (∑ p : Fin 4, G t₀ z p (τ 1) * deltaChristoffel G t₀ z p (σ 1) (τ 0))) z₀ :=
        hP_d.const_mul _
      have hcPR_d : DifferentiableAt ℝ (fun z => (((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
          (∑ p : Fin 4, G t₀ z p (τ 1) * deltaChristoffel G t₀ z p (σ 1) (τ 0))) *
          curvatureCovariant (G t₀) z (vec4 (σ 2) (σ 3) (τ 2) (τ 3))) z₀ :=
        hcP_d.fun_mul hR_d
      have htr_eq : -(1 / 2 : ℝ) * (Real.sqrt (G t₀ z₀).det)⁻¹ *
            (∑ a : Fin 4, ∑ b : Fin 4, (G t₀ z₀)⁻¹ a b * coordinateDerivative (σ 0) (fun y => G t₀ y b a) z₀) =
          -(Real.sqrt (G t₀ z₀).det)⁻¹ * ∑ c : Fin 4, christoffel (G t₀) z₀ c (σ 0) c := by
        have htr := christoffel_trace h.at_t (σ 0)
        rw [htr]; ring
      rw [coordDeriv_mul hsq_d hcPR_d,
          coordDeriv_mul hcP_d hR_d,
          coordDeriv_const_mul _ hP_d,
          coordDeriv_inv_sqrt_det (fun a b => (h.at_t.1 a b).differentiableAt (by simp)) hdet_pos,
          htr_eq]
      -- Expand `∂_{σ 0} (∑ p, G p (τ 1) * δΓ p (σ 1) (τ 0))` via `metric_compat` + `covDerivDeltaΓ`:
      have hdP : coordinateDerivative (σ 0)
            (fun z => ∑ p : Fin 4, G t₀ z p (τ 1) * deltaChristoffel G t₀ z p (σ 1) (τ 0)) z₀ =
          (∑ p : Fin 4, G₀ p (τ 1) * covDerivDeltaΓ G t₀ z₀ (σ 0) p (σ 1) (τ 0)) +
          (∑ c : Fin 4, Γ₀ c (σ 0) (σ 1) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p c (τ 0))) +
          (∑ q : Fin 4, Γ₀ q (σ 0) (τ 0) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) q)) +
          (∑ q : Fin 4, Γ₀ q (σ 0) (τ 1) * (∑ p : Fin 4, G₀ p q * δΓ p (σ 1) (τ 0))) := by
        have hterm_d : ∀ p : Fin 4, DifferentiableAt ℝ (fun z => G t₀ z p (τ 1) * deltaChristoffel G t₀ z p (σ 1) (τ 0)) z₀ :=
          fun p => ((h.at_t.1 p (τ 1)).differentiableAt (by simp)).fun_mul
            (((contDiffAt_deltaChristoffel h p (σ 1) (τ 0)).comp z₀ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
        rw [coordDeriv_sum Finset.univ (fun p _ => hterm_d p)]
        have hpt : ∀ p : Fin 4, coordinateDerivative (σ 0) (fun z => G t₀ z p (τ 1) * deltaChristoffel G t₀ z p (σ 1) (τ 0)) z₀ =
            G₀ p (τ 1) * coordinateDerivative (σ 0) (fun z => deltaChristoffel G t₀ z p (σ 1) (τ 0)) z₀ +
            (∑ q : Fin 4, (Γ₀ q (σ 0) p * G₀ q (τ 1) + Γ₀ q (σ 0) (τ 1) * G₀ p q)) * δΓ p (σ 1) (τ 0) := by
          intro p
          have hδ_d : DifferentiableAt ℝ (fun z => deltaChristoffel G t₀ z p (σ 1) (τ 0)) z₀ :=
            ((contDiffAt_deltaChristoffel h p (σ 1) (τ 0)).comp z₀ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
          rw [coordDeriv_mul ((h.at_t.1 p (τ 1)).differentiableAt (by simp)) hδ_d,
            metric_compat h.at_t (σ 0) p (τ 1)]
          dsimp only [G₀, Γ₀, δΓ]; ring
        simp_rw [hpt]
        rw [Finset.sum_add_distrib]
        unfold covDerivDeltaΓ
        -- Cancel `∑ p q, Γ₀ q (σ 0) p * G₀ q (τ 1) * δΓ p (σ 1) (τ 0)` with `∑ p c, G₀ p (τ 1) * Γ₀ p (σ 0) c * δΓ c (σ 1) (τ 0)`!
        have hcan : (∑ p : Fin 4, (∑ q : Fin 4, Γ₀ q (σ 0) p * G₀ q (τ 1)) * δΓ p (σ 1) (τ 0)) =
            ∑ p : Fin 4, G₀ p (τ 1) * ∑ c : Fin 4, Γ₀ p (σ 0) c * δΓ c (σ 1) (τ 0) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
        have hrew2 : ∀ f : Fin 4 → Fin 4 → ℝ,
            (∑ p : Fin 4, G₀ p (τ 1) * ∑ c : Fin 4, f c p) = ∑ c : Fin 4, ∑ p : Fin 4, G₀ p (τ 1) * f c p := fun f => by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        have hsum_split : (∑ p : Fin 4, (∑ q : Fin 4, (Γ₀ q (σ 0) p * G₀ q (τ 1) + Γ₀ q (σ 0) (τ 1) * G₀ p q)) * δΓ p (σ 1) (τ 0)) =
            (∑ p : Fin 4, (∑ q : Fin 4, Γ₀ q (σ 0) p * G₀ q (τ 1)) * δΓ p (σ 1) (τ 0)) +
            (∑ q : Fin 4, Γ₀ q (σ 0) (τ 1) * ∑ p : Fin 4, G₀ p q * δΓ p (σ 1) (τ 0)) := by
          simp_rw [Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
          congr 1
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
        rw [hsum_split, hcan]
        simp only [G₀, Γ₀, δΓ, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hm1 : (∑ p : Fin 4, G t₀ z₀ p (τ 1) * ∑ c : Fin 4, christoffel (G t₀) z₀ c (σ 0) (σ 1) * deltaChristoffel G t₀ z₀ p c (τ 0)) =
            ∑ c : Fin 4, christoffel (G t₀) z₀ c (σ 0) (σ 1) * ∑ p : Fin 4, G t₀ z₀ p (τ 1) * deltaChristoffel G t₀ z₀ p c (τ 0) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ => by ring
        have hm2 : (∑ p : Fin 4, G t₀ z₀ p (τ 1) * ∑ c : Fin 4, christoffel (G t₀) z₀ c (σ 0) (τ 0) * deltaChristoffel G t₀ z₀ p (σ 1) c) =
            ∑ q : Fin 4, christoffel (G t₀) z₀ q (σ 0) (τ 0) * ∑ p : Fin 4, G t₀ z₀ p (τ 1) * deltaChristoffel G t₀ z₀ p (σ 1) q := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
        rw [hm1, hm2]; ring
      have hdR : coordinateDerivative (σ 0) (fun z => curvatureCovariant (G t₀) z (vec4 (σ 2) (σ 3) (τ 2) (τ 3))) z₀ =
          covDerivR (G t₀) z₀ (σ 0) (σ 2) (σ 3) (τ 2) (τ 3)
          + ∑ q : Fin 4, Γ₀ q (σ 0) (σ 2) * R₀ q (σ 3) (τ 2) (τ 3)
          + ∑ q : Fin 4, Γ₀ q (σ 0) (σ 3) * R₀ (σ 2) q (τ 2) (τ 3)
          + ∑ q : Fin 4, Γ₀ q (σ 0) (τ 2) * R₀ (σ 2) (σ 3) q (τ 3)
          + ∑ q : Fin 4, Γ₀ q (σ 0) (τ 3) * R₀ (σ 2) (σ 3) (τ 2) q := by
        unfold covDerivR; dsimp only [Γ₀, R₀]; ring
      rw [hdP, hdR]
      dsimp only [G₀, det₀, R₀, Γ₀, δΓ]
      have hmul_sum : ∀ (c : ℝ) (f : Fin 4 → ℝ), c * ∑ q : Fin 4, f q = ∑ q : Fin 4, c * f q :=
        fun _ _ => Finset.mul_sum ..
      have hsum_mul : ∀ (f : Fin 4 → ℝ) (c : ℝ), (∑ q : Fin 4, f q) * c = ∑ q : Fin 4, f q * c :=
        fun _ _ => Finset.sum_mul ..
      have ha1 : (∑ p : Fin 4, G t₀ z₀ p (τ 1) * deltaChristoffel G t₀ z₀ p (σ 1) (τ 0)) *
            (∑ q : Fin 4, christoffel (G t₀) z₀ q (σ 0) (τ 2) * curvatureCovariant (G t₀) z₀ (vec4 (σ 2) (σ 3) q (τ 3))) =
          ∑ q : Fin 4, christoffel (G t₀) z₀ q (σ 0) (τ 2) *
            (∑ p : Fin 4, G t₀ z₀ p (τ 1) * deltaChristoffel G t₀ z₀ p (σ 1) (τ 0)) *
            curvatureCovariant (G t₀) z₀ (vec4 (σ 2) (σ 3) q (τ 3)) := by
        rw [hmul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      have ha2 : (∑ p : Fin 4, G t₀ z₀ p (τ 1) * deltaChristoffel G t₀ z₀ p (σ 1) (τ 0)) *
            (∑ q : Fin 4, christoffel (G t₀) z₀ q (σ 0) (τ 3) * curvatureCovariant (G t₀) z₀ (vec4 (σ 2) (σ 3) (τ 2) q)) =
          ∑ q : Fin 4, christoffel (G t₀) z₀ q (σ 0) (τ 3) *
            (∑ p : Fin 4, G t₀ z₀ p (τ 1) * deltaChristoffel G t₀ z₀ p (σ 1) (τ 0)) *
            curvatureCovariant (G t₀) z₀ (vec4 (σ 2) (σ 3) (τ 2) q) := by
        rw [hmul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      have ha3 : (∑ q : Fin 4, christoffel (G t₀) z₀ q (σ 0) (τ 0) *
              (∑ p : Fin 4, G t₀ z₀ p (τ 1) * deltaChristoffel G t₀ z₀ p (σ 1) q)) *
            curvatureCovariant (G t₀) z₀ (vec4 (σ 2) (σ 3) (τ 2) (τ 3)) =
          ∑ q : Fin 4, christoffel (G t₀) z₀ q (σ 0) (τ 0) *
            (∑ p : Fin 4, G t₀ z₀ p (τ 1) * deltaChristoffel G t₀ z₀ p (σ 1) q) *
            curvatureCovariant (G t₀) z₀ (vec4 (σ 2) (σ 3) (τ 2) (τ 3)) := hsum_mul _ _
      have ha4 : (∑ q : Fin 4, christoffel (G t₀) z₀ q (σ 0) (τ 1) *
              (∑ p : Fin 4, G t₀ z₀ p q * deltaChristoffel G t₀ z₀ p (σ 1) (τ 0))) *
            curvatureCovariant (G t₀) z₀ (vec4 (σ 2) (σ 3) (τ 2) (τ 3)) =
          ∑ q : Fin 4, christoffel (G t₀) z₀ q (σ 0) (τ 1) *
            (∑ p : Fin 4, G t₀ z₀ p q * deltaChristoffel G t₀ z₀ p (σ 1) (τ 0)) *
            curvatureCovariant (G t₀) z₀ (vec4 (σ 2) (σ 3) (τ 2) (τ 3)) := hsum_mul _ _
      linear_combination
        (Real.sqrt (G t₀ z₀).det)⁻¹ * (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * (ha1 + ha2 + ha3 + ha4)
    simp_rw [hexp_term]
    -- Now prove each of the 4 extra blocks sums to 0 over `(σ, τ)`!
    -- Block 1: Second Bianchi (`covDerivR`) sums to 0 over `σ`!
    have hB1 : ∀ τ : Equiv.Perm (Fin 4),
        (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
          (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) *
          covDerivR (G t₀) z₀ (σ 0) (σ 2) (σ 3) (τ 2) (τ 3)) = 0 := by
      intro τ
      let cyc : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3
      have hcs : ∀ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign (σ * cyc) : ℝ) = (Equiv.Perm.sign σ : ℝ) := fun σ => by
        rw [map_mul, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; simp
      have hc0 : ∀ σ : Equiv.Perm (Fin 4), (σ * cyc) 0 = σ 2 := fun σ => by
        simp [Equiv.Perm.mul_apply, show cyc 0 = 2 by decide]
      have hc1 : ∀ σ : Equiv.Perm (Fin 4), (σ * cyc) 1 = σ 1 := fun σ => by
        simp [Equiv.Perm.mul_apply, show cyc 1 = 1 by decide]
      have hc2 : ∀ σ : Equiv.Perm (Fin 4), (σ * cyc) 2 = σ 3 := fun σ => by
        simp [Equiv.Perm.mul_apply, show cyc 2 = 3 by decide]
      have hc3 : ∀ σ : Equiv.Perm (Fin 4), (σ * cyc) 3 = σ 0 := fun σ => by
        simp [Equiv.Perm.mul_apply, show cyc 3 = 0 by decide]
      let S : ℝ := ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
        (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) *
        covDerivR (G t₀) z₀ (σ 0) (σ 2) (σ 3) (τ 2) (τ 3)
      have hS1 : S = ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
          (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) *
          covDerivR (G t₀) z₀ (σ 2) (σ 3) (σ 0) (τ 2) (τ 3) := by
        calc S = ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign (σ * cyc) : ℝ) *
              (∑ p : Fin 4, G₀ p (τ 1) * δΓ p ((σ * cyc) 1) (τ 0)) *
              covDerivR (G t₀) z₀ ((σ * cyc) 0) ((σ * cyc) 2) ((σ * cyc) 3) (τ 2) (τ 3) :=
            (Fintype.sum_equiv (Equiv.mulRight cyc) _ _ (fun _ => rfl)).symm
          _ = _ := by
            refine Finset.sum_congr rfl fun σ _ => by rw [hcs, hc0, hc1, hc2, hc3]
      have hS2 : S = ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
          (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) *
          covDerivR (G t₀) z₀ (σ 3) (σ 0) (σ 2) (τ 2) (τ 3) := by
        have hS2a : S = ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign (σ * cyc) : ℝ) *
            (∑ p : Fin 4, G₀ p (τ 1) * δΓ p ((σ * cyc) 1) (τ 0)) *
            covDerivR (G t₀) z₀ ((σ * cyc) 2) ((σ * cyc) 3) ((σ * cyc) 0) (τ 2) (τ 3) := by
          rw [hS1]
          exact (Fintype.sum_equiv (Equiv.mulRight cyc) _ _ (fun _ => rfl)).symm
        rw [hS2a]
        refine Finset.sum_congr rfl fun σ _ => by rw [hcs, hc0, hc1, hc2, hc3]
      have h3S : 3 * S = 0 := by
        have : S + S + S = 0 := by
          conv_lhs => arg 1; arg 2; rw [hS1]
          conv_lhs => arg 2; rw [hS2]
          dsimp only [S]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun σ _ => ?_
          have hb := curvature_second_bianchi h.at_t (σ 0) (σ 2) (σ 3) (τ 2) (τ 3)
          calc _ = (Equiv.Perm.sign σ : ℝ) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) *
                (covDerivR (G t₀) z₀ (σ 0) (σ 2) (σ 3) (τ 2) (τ 3) +
                 covDerivR (G t₀) z₀ (σ 2) (σ 3) (σ 0) (τ 2) (τ 3) +
                 covDerivR (G t₀) z₀ (σ 3) (σ 0) (σ 2) (τ 2) (τ 3)) := by ring
            _ = 0 := by rw [hb, mul_zero]
        linarith
      linarith
    -- Block 2: Symmetric `Γ₀ c (σ 0) (σ 1)` summed against `σ.sign` vanishes (via `swap 0 1`)!
    have hB2 : ∀ τ : Equiv.Perm (Fin 4),
        (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
          (∑ c : Fin 4, Γ₀ c (σ 0) (σ 1) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p c (τ 0))) *
          R₀ (σ 2) (σ 3) (τ 2) (τ 3)) = 0 := by
      intro τ
      have hneg : ∀ (f : Equiv.Perm (Fin 4) → ℝ),
          (∀ σ, f (σ * Equiv.swap (0 : Fin 4) 1) = -f σ) → ∑ σ : Equiv.Perm (Fin 4), f σ = 0 := by
        intro f hf
        have h1 : ∑ σ : Equiv.Perm (Fin 4), f σ = ∑ σ : Equiv.Perm (Fin 4), f (σ * Equiv.swap (0 : Fin 4) 1) :=
          (Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (0 : Fin 4) 1)) _ _ (fun _ => rfl)).symm
        simp_rw [hf, Finset.sum_neg_distrib] at h1
        linarith
      refine hneg _ fun σ => ?_
      have hs : (Equiv.Perm.sign (σ * Equiv.swap (0 : Fin 4) 1) : ℝ) = -(Equiv.Perm.sign σ : ℝ) := by
        rw [map_mul, Equiv.Perm.sign_swap (by decide)]; simp
      rw [hs, show (σ * Equiv.swap (0 : Fin 4) 1) 0 = σ 1 by simp [Equiv.Perm.mul_apply],
          show (σ * Equiv.swap (0 : Fin 4) 1) 1 = σ 0 by simp [Equiv.Perm.mul_apply],
          show (σ * Equiv.swap (0 : Fin 4) 1) 2 = σ 2 by simp [Equiv.Perm.mul_apply, show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide],
          show (σ * Equiv.swap (0 : Fin 4) 1) 3 = σ 3 by simp [Equiv.Perm.mul_apply, show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide]]
      have hΓs : ∀ c, Γ₀ c (σ 1) (σ 0) = Γ₀ c (σ 0) (σ 1) := fun c => christoffel_symm h.at_t c (σ 1) (σ 0)
      simp_rw [hΓs]; ring
    -- Block 3: Symmetric `Γ₀ q (σ 0) (σ 2)` (via `swap 0 2`) and `Γ₀ q (σ 0) (σ 3)` (via `swap 0 3`) vanish!
    have hB3 : ∀ τ : Equiv.Perm (Fin 4),
        (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
          (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) *
          (∑ q : Fin 4, Γ₀ q (σ 0) (σ 2) * R₀ q (σ 3) (τ 2) (τ 3) +
           ∑ q : Fin 4, Γ₀ q (σ 0) (σ 3) * R₀ (σ 2) q (τ 2) (τ 3))) = 0 := by
      intro τ
      have hneg_sw : ∀ (a b : Fin 4) (hab : a ≠ b) (f : Equiv.Perm (Fin 4) → ℝ),
          (∀ σ, f (σ * Equiv.swap a b) = -f σ) → ∑ σ : Equiv.Perm (Fin 4), f σ = 0 := by
        intro a b _ f hf
        have h1 : ∑ σ : Equiv.Perm (Fin 4), f σ = ∑ σ : Equiv.Perm (Fin 4), f (σ * Equiv.swap a b) :=
          (Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a b)) _ _ (fun _ => rfl)).symm
        simp_rw [hf, Finset.sum_neg_distrib] at h1; linarith
      simp_rw [mul_add, Finset.sum_add_distrib]
      have h3a : (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
          (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) *
          ∑ q : Fin 4, Γ₀ q (σ 0) (σ 2) * R₀ q (σ 3) (τ 2) (τ 3)) = 0 := by
        refine hneg_sw 0 2 (by decide) _ fun σ => ?_
        have hs : (Equiv.Perm.sign (σ * Equiv.swap (0 : Fin 4) 2) : ℝ) = -(Equiv.Perm.sign σ : ℝ) := by
          rw [map_mul, Equiv.Perm.sign_swap (by decide)]; simp
        rw [hs, show (σ * Equiv.swap (0 : Fin 4) 2) 0 = σ 2 by simp [Equiv.Perm.mul_apply],
            show (σ * Equiv.swap (0 : Fin 4) 2) 1 = σ 1 by simp [Equiv.Perm.mul_apply, show Equiv.swap (0 : Fin 4) 2 1 = 1 by decide],
            show (σ * Equiv.swap (0 : Fin 4) 2) 2 = σ 0 by simp [Equiv.Perm.mul_apply],
            show (σ * Equiv.swap (0 : Fin 4) 2) 3 = σ 3 by simp [Equiv.Perm.mul_apply, show Equiv.swap (0 : Fin 4) 2 3 = 3 by decide]]
        have hΓs : ∀ q, Γ₀ q (σ 2) (σ 0) = Γ₀ q (σ 0) (σ 2) := fun q => christoffel_symm h.at_t q (σ 2) (σ 0)
        simp_rw [hΓs]; ring
      have h3b : (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
          (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) *
          ∑ q : Fin 4, Γ₀ q (σ 0) (σ 3) * R₀ (σ 2) q (τ 2) (τ 3)) = 0 := by
        refine hneg_sw 0 3 (by decide) _ fun σ => ?_
        have hs : (Equiv.Perm.sign (σ * Equiv.swap (0 : Fin 4) 3) : ℝ) = -(Equiv.Perm.sign σ : ℝ) := by
          rw [map_mul, Equiv.Perm.sign_swap (by decide)]; simp
        rw [hs, show (σ * Equiv.swap (0 : Fin 4) 3) 0 = σ 3 by simp [Equiv.Perm.mul_apply],
            show (σ * Equiv.swap (0 : Fin 4) 3) 1 = σ 1 by simp [Equiv.Perm.mul_apply, show Equiv.swap (0 : Fin 4) 3 1 = 1 by decide],
            show (σ * Equiv.swap (0 : Fin 4) 3) 2 = σ 2 by simp [Equiv.Perm.mul_apply, show Equiv.swap (0 : Fin 4) 3 2 = 2 by decide],
            show (σ * Equiv.swap (0 : Fin 4) 3) 3 = σ 0 by simp [Equiv.Perm.mul_apply]]
        have hΓs : ∀ q, Γ₀ q (σ 3) (σ 0) = Γ₀ q (σ 0) (σ 3) := fun q => christoffel_symm h.at_t q (σ 3) (σ 0)
        simp_rw [hΓs]; ring
      rw [h3a, h3b, add_zero]
    -- Block 4: The 4 `τ`-connection terms cancel `- (∑ c, Γ₀ c (σ 0) c)` by `permSum4_schouten`!
    have hB4 : ∀ σ : Equiv.Perm (Fin 4),
        (∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ : ℝ) *
          ((∑ q : Fin 4, Γ₀ q (σ 0) (τ 0) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) q) * R₀ (σ 2) (σ 3) (τ 2) (τ 3))
          + (∑ q : Fin 4, Γ₀ q (σ 0) (τ 1) * (∑ p : Fin 4, G₀ p q * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) (τ 3))
          + (∑ q : Fin 4, Γ₀ q (σ 0) (τ 2) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) q (τ 3))
          + (∑ q : Fin 4, Γ₀ q (σ 0) (τ 3) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) q)
          - (∑ c : Fin 4, Γ₀ c (σ 0) c) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) (τ 3))) = 0 := by
      intro σ
      let M : Matrix (Fin 4) (Fin 4) ℝ := fun a q => Γ₀ q (σ 0) a
      let T (a b c d : Fin 4) : ℝ :=
        (∑ p : Fin 4, G₀ p b * δΓ p (σ 1) a) * R₀ (σ 2) (σ 3) c d
      have hsch := permSum4_schouten M T
      have htr : M.trace = ∑ c : Fin 4, Γ₀ c (σ 0) c := by simp [Matrix.trace, Matrix.diag, M]
      have hrew : (∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ : ℝ) *
          ((∑ q : Fin 4, Γ₀ q (σ 0) (τ 0) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) q) * R₀ (σ 2) (σ 3) (τ 2) (τ 3))
          + (∑ q : Fin 4, Γ₀ q (σ 0) (τ 1) * (∑ p : Fin 4, G₀ p q * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) (τ 3))
          + (∑ q : Fin 4, Γ₀ q (σ 0) (τ 2) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) q (τ 3))
          + (∑ q : Fin 4, Γ₀ q (σ 0) (τ 3) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) q)
          - (∑ c : Fin 4, Γ₀ c (σ 0) c) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) (τ 3))) =
          (∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ : ℝ) *
            ((∑ q : Fin 4, M (τ 0) q * T q (τ 1) (τ 2) (τ 3)) +
             (∑ q : Fin 4, M (τ 1) q * T (τ 0) q (τ 2) (τ 3)) +
             (∑ q : Fin 4, M (τ 2) q * T (τ 0) (τ 1) q (τ 3)) +
             (∑ q : Fin 4, M (τ 3) q * T (τ 0) (τ 1) (τ 2) q))) -
          M.trace * permSum4 T := by
        rw [htr, permSum4, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun τ _ => ?_
        dsimp only [M, T]
        have hq1 : (∑ q : Fin 4, Γ₀ q (σ 0) (τ 0) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) q) * R₀ (σ 2) (σ 3) (τ 2) (τ 3)) =
            ∑ q : Fin 4, Γ₀ q (σ 0) (τ 0) * ((∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) q) * R₀ (σ 2) (σ 3) (τ 2) (τ 3)) :=
          Finset.sum_congr rfl fun _ _ => by ring
        have hq2 : (∑ q : Fin 4, Γ₀ q (σ 0) (τ 1) * (∑ p : Fin 4, G₀ p q * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) (τ 3)) =
            ∑ q : Fin 4, Γ₀ q (σ 0) (τ 1) * ((∑ p : Fin 4, G₀ p q * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) (τ 3)) :=
          Finset.sum_congr rfl fun _ _ => by ring
        have hq3 : (∑ q : Fin 4, Γ₀ q (σ 0) (τ 2) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) q (τ 3)) =
            ∑ q : Fin 4, Γ₀ q (σ 0) (τ 2) * ((∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) q (τ 3)) :=
          Finset.sum_congr rfl fun _ _ => by ring
        have hq4 : (∑ q : Fin 4, Γ₀ q (σ 0) (τ 3) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) q) =
            ∑ q : Fin 4, Γ₀ q (σ 0) (τ 3) * ((∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) q) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [hq1, hq2, hq3, hq4]; ring
      rw [hrew, hsch, sub_self]
    -- Combine Core + B1 + B2 + B3 + B4!
    have hsplit_all :
        (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
          (Real.sqrt det₀)⁻¹ * (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
            ( (∑ p : Fin 4, G₀ p (τ 1) * covDerivDeltaΓ G t₀ z₀ (σ 0) p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) (τ 3)
            + (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * covDerivR (G t₀) z₀ (σ 0) (σ 2) (σ 3) (τ 2) (τ 3)
            + (∑ c : Fin 4, Γ₀ c (σ 0) (σ 1) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p c (τ 0))) * R₀ (σ 2) (σ 3) (τ 2) (τ 3)
            + (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) *
                (∑ q : Fin 4, Γ₀ q (σ 0) (σ 2) * R₀ q (σ 3) (τ 2) (τ 3) +
                 ∑ q : Fin 4, Γ₀ q (σ 0) (σ 3) * R₀ (σ 2) q (τ 2) (τ 3))
            + ( (∑ q : Fin 4, Γ₀ q (σ 0) (τ 0) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) q) * R₀ (σ 2) (σ 3) (τ 2) (τ 3))
              + (∑ q : Fin 4, Γ₀ q (σ 0) (τ 1) * (∑ p : Fin 4, G₀ p q * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) (τ 3))
              + (∑ q : Fin 4, Γ₀ q (σ 0) (τ 2) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) q (τ 3))
              + (∑ q : Fin 4, Γ₀ q (σ 0) (τ 3) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) q)
              - (∑ c : Fin 4, Γ₀ c (σ 0) c) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) (τ 3) ) )) =
        Core +
        (Real.sqrt det₀)⁻¹ * (∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ : ℝ) *
          (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
            (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * covDerivR (G t₀) z₀ (σ 0) (σ 2) (σ 3) (τ 2) (τ 3))) +
        (Real.sqrt det₀)⁻¹ * (∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ : ℝ) *
          (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
            (∑ c : Fin 4, Γ₀ c (σ 0) (σ 1) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p c (τ 0))) * R₀ (σ 2) (σ 3) (τ 2) (τ 3))) +
        (Real.sqrt det₀)⁻¹ * (∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ : ℝ) *
          (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
            (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) *
              (∑ q : Fin 4, Γ₀ q (σ 0) (σ 2) * R₀ q (σ 3) (τ 2) (τ 3) +
               ∑ q : Fin 4, Γ₀ q (σ 0) (σ 3) * R₀ (σ 2) q (τ 2) (τ 3)))) +
        (Real.sqrt det₀)⁻¹ * (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
          (∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign τ : ℝ) *
            ((∑ q : Fin 4, Γ₀ q (σ 0) (τ 0) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) q) * R₀ (σ 2) (σ 3) (τ 2) (τ 3))
            + (∑ q : Fin 4, Γ₀ q (σ 0) (τ 1) * (∑ p : Fin 4, G₀ p q * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) (τ 3))
            + (∑ q : Fin 4, Γ₀ q (σ 0) (τ 2) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) q (τ 3))
            + (∑ q : Fin 4, Γ₀ q (σ 0) (τ 3) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) q)
            - (∑ c : Fin 4, Γ₀ c (σ 0) c) * (∑ p : Fin 4, G₀ p (τ 1) * δΓ p (σ 1) (τ 0)) * R₀ (σ 2) (σ 3) (τ 2) (τ 3)))) := by
      dsimp only [Core, variationalCore, G₀, det₀, R₀]
      have h5 : ∀ (A B C D E : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → ℝ),
          (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
            (Real.sqrt (G t₀ z₀).det)⁻¹ * (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
              (A σ τ + B σ τ + C σ τ + D σ τ + E σ τ)) =
          ((Real.sqrt (G t₀ z₀).det)⁻¹ * ∑ σ, ∑ τ, (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * A σ τ) +
          ((Real.sqrt (G t₀ z₀).det)⁻¹ * ∑ τ, (Equiv.Perm.sign τ : ℝ) * ∑ σ, (Equiv.Perm.sign σ : ℝ) * B σ τ) +
          ((Real.sqrt (G t₀ z₀).det)⁻¹ * ∑ τ, (Equiv.Perm.sign τ : ℝ) * ∑ σ, (Equiv.Perm.sign σ : ℝ) * C σ τ) +
          ((Real.sqrt (G t₀ z₀).det)⁻¹ * ∑ τ, (Equiv.Perm.sign τ : ℝ) * ∑ σ, (Equiv.Perm.sign σ : ℝ) * D σ τ) +
          ((Real.sqrt (G t₀ z₀).det)⁻¹ * ∑ σ, (Equiv.Perm.sign σ : ℝ) * ∑ τ, (Equiv.Perm.sign τ : ℝ) * E σ τ) := by
        intro A B C D E
        have hsp : (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
            (Real.sqrt (G t₀ z₀).det)⁻¹ * (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
              (A σ τ + B σ τ + C σ τ + D σ τ + E σ τ)) =
            (∑ σ, ∑ τ, (Real.sqrt (G t₀ z₀).det)⁻¹ * (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * A σ τ) +
            (∑ σ, ∑ τ, (Real.sqrt (G t₀ z₀).det)⁻¹ * (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * B σ τ) +
            (∑ σ, ∑ τ, (Real.sqrt (G t₀ z₀).det)⁻¹ * (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * C σ τ) +
            (∑ σ, ∑ τ, (Real.sqrt (G t₀ z₀).det)⁻¹ * (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * D σ τ) +
            (∑ σ, ∑ τ, (Real.sqrt (G t₀ z₀).det)⁻¹ * (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * E σ τ) := by
          simp only [mul_add, Finset.sum_add_distrib]
        rw [hsp]
        have hf1 : ∀ (X : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → ℝ),
            (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
              (Real.sqrt (G t₀ z₀).det)⁻¹ * (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * X σ τ) =
            (Real.sqrt (G t₀ z₀).det)⁻¹ * ∑ σ, ∑ τ, (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * X σ τ := fun X => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => by ring
        have hf2 : ∀ (X : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → ℝ),
            (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
              (Real.sqrt (G t₀ z₀).det)⁻¹ * (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * X σ τ) =
            (Real.sqrt (G t₀ z₀).det)⁻¹ * ∑ τ, (Equiv.Perm.sign τ : ℝ) * ∑ σ, (Equiv.Perm.sign σ : ℝ) * X σ τ := fun X => by
          rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
        have hf3 : ∀ (X : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → ℝ),
            (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
              (Real.sqrt (G t₀ z₀).det)⁻¹ * (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) * X σ τ) =
            (Real.sqrt (G t₀ z₀).det)⁻¹ * ∑ σ, (Equiv.Perm.sign σ : ℝ) * ∑ τ, (Equiv.Perm.sign τ : ℝ) * X σ τ := fun X => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => by ring
        rw [hf1 A, hf2 B, hf2 C, hf2 D, hf3 E]
      rw [h5]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
      · congr 1; refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
      · congr 1; refine Finset.sum_congr rfl fun τ _ => by congr 1; refine Finset.sum_congr rfl fun σ _ => by ring
      · congr 1; refine Finset.sum_congr rfl fun τ _ => by congr 1; refine Finset.sum_congr rfl fun σ _ => by ring
      · congr 1; refine Finset.sum_congr rfl fun τ _ => by congr 1; refine Finset.sum_congr rfl fun σ _ => by ring
      · rfl
    rw [hsplit_all]
    simp_rw [hB1, hB2, hB3, hB4]
    simp
  exact hRHS

private lemma transgression_variational_identity {G : ℝ → MetricCoefficients}
    {t₀ : ℝ} {z₀ : Coordinates} (h : IsSmoothMetricFamilyAt G t₀ z₀) :
    HasDerivAt (fun s => pfaffianDensity (G s) z₀)
      (∑ i : Fin 4, coordinateDerivative i
        (fun z => Real.sqrt (G t₀ z).det * transgressionField G t₀ z i) z₀) t₀ := by
  rw [transgression_div_eq_core h]
  exact pfaffianDensity_hasDerivAt_core h

private lemma deltaChristoffel_pullback {τ : Coordinates → Coordinates}
    {G₁ G₂ : ℝ → MetricCoefficients} {t₀ : ℝ} {y₀ : Coordinates}
    (hτ_ev : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ τ y) (hJ : (jacobianMat τ y₀).det ≠ 0)
    (hG₁ : IsSmoothMetricFamilyAt G₁ t₀ (τ y₀))
    (hrel : ∀ᶠ p in 𝓝 (t₀, y₀), G₂ p.1 p.2 = (jacobianMat τ p.2)ᵀ * G₁ p.1 (τ p.2) * jacobianMat τ p.2)
    (a i j : Fin 4) :
    deltaChristoffel G₂ t₀ y₀ a i j =
      ∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
        (jacobianMat τ y₀)⁻¹ a u * jacobianMat τ y₀ m i * jacobianMat τ y₀ n j *
          deltaChristoffel G₁ t₀ (τ y₀) u m n := by
  have hev : (fun s => christoffel (G₂ s) y₀ a i j) =ᶠ[𝓝 t₀]
      fun s => (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
          (jacobianMat τ y₀)⁻¹ a u * jacobianMat τ y₀ m i * jacobianMat τ y₀ n j *
            christoffel (G₁ s) (τ y₀) u m n) +
        ∑ r : Fin 4, (jacobianMat τ y₀)⁻¹ a r * coordinateDerivative i (fun y => jacobianMat τ y r j) y₀ := by
    have hrel_t : ∀ᶠ s in 𝓝 t₀, ∀ᶠ y in 𝓝 y₀, G₂ s y = (jacobianMat τ y)ᵀ * G₁ s (τ y) * jacobianMat τ y := by
      rcases mem_nhds_prod_iff.mp hrel with ⟨U, hU, V, hV, hUV⟩
      exact Filter.mem_of_superset hU fun s hs => Filter.mem_of_superset hV fun y hy => hUV (Set.mk_mem_prod hs hy)
    have hc : ContinuousAt (fun s : ℝ => (s, τ y₀)) t₀ := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc.eventually hG₁.eventually, hrel_t] with s hs hrels
    exact christoffel_pullback hτ_ev hJ hs.at_t hrels a i j
  unfold deltaChristoffel
  rw [hev.deriv_eq]
  let C : ℝ := ∑ r : Fin 4, (jacobianMat τ y₀)⁻¹ a r * coordinateDerivative i (fun y => jacobianMat τ y r j) y₀
  have hd : HasDerivAt
      (fun s => (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
          (jacobianMat τ y₀)⁻¹ a u * jacobianMat τ y₀ m i * jacobianMat τ y₀ n j *
            christoffel (G₁ s) (τ y₀) u m n) + C)
      (∑ u : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
          (jacobianMat τ y₀)⁻¹ a u * jacobianMat τ y₀ m i * jacobianMat τ y₀ n j *
            deltaChristoffel G₁ t₀ (τ y₀) u m n) t₀ := by
    refine (HasDerivAt.fun_sum fun u _ => HasDerivAt.fun_sum fun m _ =>
      HasDerivAt.fun_sum fun n _ => ?_).add_const C
    have hcd := (contDiffAt_christoffel_family hG₁ u m n).comp t₀ (contDiffAt_id.prodMk (contDiffAt_const (c := τ y₀)))
    exact (hcd.differentiableAt (by simp)).hasDerivAt.const_mul _
  exact hd.deriv

private lemma transgressionField_pullback {τ : Coordinates → Coordinates}
    {G₁ G₂ : ℝ → MetricCoefficients} {t₀ : ℝ} {y₀ : Coordinates}
    (hτ_ev : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ τ y) (hJ : (jacobianMat τ y₀).det ≠ 0)
    (hG₁ : IsSmoothMetricFamilyAt G₁ t₀ (τ y₀))
    (hrel : ∀ᶠ p in 𝓝 (t₀, y₀), G₂ p.1 p.2 = (jacobianMat τ p.2)ᵀ * G₁ p.1 (τ p.2) * jacobianMat τ p.2)
    (i : Fin 4) :
    transgressionField G₂ t₀ y₀ i =
      ∑ m : Fin 4, (jacobianMat τ y₀)⁻¹ i m * transgressionField G₁ t₀ (τ y₀) m := by
  let J := jacobianMat τ y₀
  have hrel0 : ∀ᶠ y in 𝓝 y₀, G₂ t₀ y = (jacobianMat τ y)ᵀ * G₁ t₀ (τ y) * jacobianMat τ y := by
    have hc : ContinuousAt (fun y : Coordinates => (t₀, y)) y₀ := continuousAt_const.prodMk continuousAt_id
    exact hc.eventually hrel
  have hdet2 : (G₂ t₀ y₀).det = J.det ^ 2 * (G₁ t₀ (τ y₀)).det := by
    rw [hrel0.self_of_nhds, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hJK : ∀ r u : Fin 4, ∑ p : Fin 4, J r p * J⁻¹ p u = (1 : Matrix (Fin 4) (Fin 4) ℝ) r u := by
    intro r u
    have h1 := Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJ)
    simpa [Matrix.mul_apply] using congrFun (congrFun h1 r) u
  have hKJ : ∀ r u : Fin 4, ∑ m : Fin 4, J⁻¹ r m * J m u = (1 : Matrix (Fin 4) (Fin 4) ℝ) r u := by
    intro r u
    have h1 := Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hJ)
    simpa [Matrix.mul_apply] using congrFun (congrFun h1 r) u
  -- Pull back `∑ p, G₂ p b * δΓ₂ p j a`!
  have hGδΓ : ∀ b j a : Fin 4,
      (∑ p : Fin 4, G₂ t₀ y₀ p b * deltaChristoffel G₂ t₀ y₀ p j a) =
      ∑ q : Fin 4, ∑ s : Fin 4, ∑ t : Fin 4,
        J s b * J q j * J t a * (∑ r : Fin 4, G₁ t₀ (τ y₀) r s * deltaChristoffel G₁ t₀ (τ y₀) r q t) := by
    intro b j a
    have hG2p : ∀ p : Fin 4, G₂ t₀ y₀ p b = ∑ r : Fin 4, ∑ s : Fin 4, J r p * J s b * G₁ t₀ (τ y₀) r s := by
      intro p; rw [hrel0.self_of_nhds]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hG2p, deltaChristoffel_pullback hτ_ev hJ hG₁ hrel]
    calc (∑ p : Fin 4, (∑ r, ∑ s, J r p * J s b * G₁ t₀ (τ y₀) r s) *
            (∑ u, ∑ q, ∑ t, J⁻¹ p u * J q j * J t a * deltaChristoffel G₁ t₀ (τ y₀) u q t))
        = ∑ q : Fin 4, ∑ s : Fin 4, ∑ t : Fin 4, ∑ r : Fin 4, ∑ u : Fin 4,
            (∑ p : Fin 4, J r p * J⁻¹ p u) *
              (J s b * J q j * J t a * G₁ t₀ (τ y₀) r s * deltaChristoffel G₁ t₀ (τ y₀) u q t) := by
          have hexp6 : (∑ p : Fin 4, (∑ r, ∑ s, J r p * J s b * G₁ t₀ (τ y₀) r s) *
              (∑ u, ∑ q, ∑ t, J⁻¹ p u * J q j * J t a * deltaChristoffel G₁ t₀ (τ y₀) u q t)) =
              ∑ p : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4, ∑ u : Fin 4, ∑ q : Fin 4, ∑ t : Fin 4,
                J r p * J s b * G₁ t₀ (τ y₀) r s * (J⁻¹ p u * J q j * J t a * deltaChristoffel G₁ t₀ (τ y₀) u q t) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
          rw [hexp6]
          have hmove : ∀ (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
              (∑ p, ∑ r, ∑ s, ∑ u, ∑ q, ∑ t, f p r s u q t) =
              ∑ q, ∑ s, ∑ t, ∑ r, ∑ u, ∑ p, f p r s u q t := by
            intro f
            have hp : (∑ p, ∑ r, ∑ s, ∑ u, ∑ q, ∑ t, f p r s u q t) =
                ∑ r, ∑ s, ∑ u, ∑ q, ∑ t, ∑ p, f p r s u q t := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
            rw [hp]
            let g (r s u q t : Fin 4) := ∑ p : Fin 4, f p r s u q t
            change (∑ r, ∑ s, ∑ u, ∑ q, ∑ t, g r s u q t) = ∑ q, ∑ s, ∑ t, ∑ r, ∑ u, g r s u q t
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext s; arg 2; ext u; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
          rw [hmove]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ =>
              Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
      _ = _ := by
          simp_rw [hJK]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single r]
          · simp [Matrix.one_apply_eq]; ring
          · intro u _ hur; simp [Matrix.one_apply_ne (Ne.symm hur)]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
  -- Now pull back the double sum over `σ, τ` using `if σ 0 = i then 1 else 0 = ∑ m, J⁻¹ i m * J m (σ 0)`!
  unfold transgressionField
  have hsum_eq :
      (∑ σ : Equiv.Perm (Fin 4), if σ 0 = i then
          ∑ τ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
            (∑ p : Fin 4, G₂ t₀ y₀ p (τ 1) * deltaChristoffel G₂ t₀ y₀ p (σ 1) (τ 0)) *
            curvatureCovariant (G₂ t₀) y₀ (vec4 (σ 2) (σ 3) (τ 2) (τ 3)) else 0) =
      J.det ^ 2 * ∑ m : Fin 4, J⁻¹ i m *
        ∑ σ : Equiv.Perm (Fin 4), if σ 0 = m then
          ∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign ρ : ℝ) *
            (∑ p : Fin 4, G₁ t₀ (τ y₀) p (ρ 1) * deltaChristoffel G₁ t₀ (τ y₀) p (σ 1) (ρ 0)) *
            curvatureCovariant (G₁ t₀) (τ y₀) (vec4 (σ 2) (σ 3) (ρ 2) (ρ 3)) else 0 := by
    -- Wait: avoid variable name clash `τ` (chart map) vs `τ` (permutation)! Rename inner perm to `ρ`!
    let P₁ (j a b : Fin 4) := ∑ r : Fin 4, G₁ t₀ (τ y₀) r b * deltaChristoffel G₁ t₀ (τ y₀) r j a
    let R₁ (k l c d : Fin 4) := curvatureCovariant (G₁ t₀) (τ y₀) (vec4 k l c d)
    have hinner : ∀ σ : Equiv.Perm (Fin 4),
        (∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign ρ : ℝ) *
          (∑ p : Fin 4, G₂ t₀ y₀ p (ρ 1) * deltaChristoffel G₂ t₀ y₀ p (σ 1) (ρ 0)) *
          curvatureCovariant (G₂ t₀) y₀ (vec4 (σ 2) (σ 3) (ρ 2) (ρ 3))) =
        J.det * ∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign ρ : ℝ) *
          ((∑ q : Fin 4, J q (σ 1) * P₁ q (ρ 0) (ρ 1)) *
           (∑ u : Fin 4, ∑ v : Fin 4, J u (σ 2) * J v (σ 3) * R₁ u v (ρ 2) (ρ 3))) := by
      intro σ
      let T (a b c d : Fin 4) : ℝ :=
        (∑ q : Fin 4, J q (σ 1) * P₁ q a b) *
        (∑ u : Fin 4, ∑ v : Fin 4, J u (σ 2) * J v (σ 3) * R₁ u v c d)
      change _ = J.det * permSum4 T
      rw [← permSum4_linear_pullback J T]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [mul_assoc]; congr 1
      rw [hGδΓ (ρ 1) (σ 1) (ρ 0), curvatureCovariant_pullback hτ_ev hJ hG₁.at_t hrel0 (σ 2) (σ 3) (ρ 2) (ρ 3)]
      have hA : (∑ q : Fin 4, ∑ s : Fin 4, ∑ t : Fin 4, J s (ρ 1) * J q (σ 1) * J t (ρ 0) * P₁ q t s) =
          ∑ a : Fin 4, ∑ b : Fin 4, J a (ρ 0) * J b (ρ 1) * (∑ q : Fin 4, J q (σ 1) * P₁ q a b) := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      have hB : (∑ u : Fin 4, ∑ v : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            J u (σ 2) * J v (σ 3) * J c (ρ 2) * J d (ρ 3) * R₁ u v c d) =
          ∑ c : Fin 4, ∑ d : Fin 4, J c (ρ 2) * J d (ρ 3) *
            (∑ u : Fin 4, ∑ v : Fin 4, J u (σ 2) * J v (σ 3) * R₁ u v c d) := by
        let sw : (Fin 4 → Fin 4) ≃ (Fin 4 → Fin 4) :=
          { toFun := fun I => vec4 (I 2) (I 3) (I 0) (I 1)
            invFun := fun I => vec4 (I 2) (I 3) (I 0) (I 1)
            left_inv := fun I => by ext m; fin_cases m <;> rfl
            right_inv := fun I => by ext m; fin_cases m <;> rfl }
        simp only [Finset.mul_sum]
        rw [← sum_fin4_fun (fun u v c d => J u (σ 2) * J v (σ 3) * J c (ρ 2) * J d (ρ 3) * R₁ u v c d),
            ← sum_fin4_fun (fun c d u v => J c (ρ 2) * J d (ρ 3) * (J u (σ 2) * J v (σ 3) * R₁ u v c d))]
        refine Fintype.sum_equiv sw _ _ fun I => ?_
        change J (I 0) (σ 2) * J (I 1) (σ 3) * J (I 2) (ρ 2) * J (I 3) (ρ 3) * R₁ (I 0) (I 1) (I 2) (I 3) =
          J (I 2) (ρ 2) * J (I 3) (ρ 3) * (J (I 0) (σ 2) * J (I 1) (σ 3) * R₁ (I 0) (I 1) (I 2) (I 3))
        ring
      rw [hA, hB]
      dsimp only [T]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    -- Replace `if σ 0 = i` with `∑ m, J⁻¹ i m * J m (σ 0)` and apply `permSum4_linear_pullback J` on `σ`!
    have hdelta : ∀ σ : Equiv.Perm (Fin 4),
        (if σ 0 = i then (1 : ℝ) else 0) = ∑ m : Fin 4, J⁻¹ i m * J m (σ 0) := fun σ => by
      rw [hKJ i (σ 0)]
      by_cases h : σ 0 = i
      · rw [h]; simp
      · simp [h, Matrix.one_apply_ne (Ne.symm h)]
    have houter :
        (∑ σ : Equiv.Perm (Fin 4), if σ 0 = i then
            ∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign ρ : ℝ) *
              (∑ p : Fin 4, G₂ t₀ y₀ p (ρ 1) * deltaChristoffel G₂ t₀ y₀ p (σ 1) (ρ 0)) *
              curvatureCovariant (G₂ t₀) y₀ (vec4 (σ 2) (σ 3) (ρ 2) (ρ 3)) else 0) =
        J.det * ∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign ρ : ℝ) *
          ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
            ∑ m : Fin 4, ∑ q : Fin 4, ∑ u : Fin 4, ∑ v : Fin 4,
              J m (σ 0) * J q (σ 1) * J u (σ 2) * J v (σ 3) * (J⁻¹ i m * P₁ q (ρ 0) (ρ 1) * R₁ u v (ρ 2) (ρ 3)) := by
      have h1 : ∀ σ : Equiv.Perm (Fin 4),
          (if σ 0 = i then
            ∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign ρ : ℝ) *
              (∑ p : Fin 4, G₂ t₀ y₀ p (ρ 1) * deltaChristoffel G₂ t₀ y₀ p (σ 1) (ρ 0)) *
              curvatureCovariant (G₂ t₀) y₀ (vec4 (σ 2) (σ 3) (ρ 2) (ρ 3)) else 0) =
          (∑ m : Fin 4, J⁻¹ i m * J m (σ 0)) * (Equiv.Perm.sign σ : ℝ) *
            (J.det * ∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign ρ : ℝ) *
              ((∑ q : Fin 4, J q (σ 1) * P₁ q (ρ 0) (ρ 1)) *
               (∑ u : Fin 4, ∑ v : Fin 4, J u (σ 2) * J v (σ 3) * R₁ u v (ρ 2) (ρ 3)))) := by
        intro σ
        rw [← hdelta σ, ← hinner σ]
        by_cases h : σ 0 = i
        · simp only [h, ↓reduceIte, one_mul]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => by ring
        · simp [h]
      simp_rw [h1]
      rw [Finset.mul_sum]
      have hsw : ∀ σ : Equiv.Perm (Fin 4),
          (∑ m : Fin 4, J⁻¹ i m * J m (σ 0)) * (Equiv.Perm.sign σ : ℝ) *
            (J.det * ∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign ρ : ℝ) *
              ((∑ q : Fin 4, J q (σ 1) * P₁ q (ρ 0) (ρ 1)) *
               (∑ u : Fin 4, ∑ v : Fin 4, J u (σ 2) * J v (σ 3) * R₁ u v (ρ 2) (ρ 3)))) =
          ∑ ρ : Equiv.Perm (Fin 4), J.det * ((Equiv.Perm.sign ρ : ℝ) * ((Equiv.Perm.sign σ : ℝ) *
            ∑ m : Fin 4, ∑ q : Fin 4, ∑ u : Fin 4, ∑ v : Fin 4,
              J m (σ 0) * J q (σ 1) * J u (σ 2) * J v (σ 3) * (J⁻¹ i m * P₁ q (ρ 0) (ρ 1) * R₁ u v (ρ 2) (ρ 3)))) := by
        intro σ
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        have hexp4 : (∑ m : Fin 4, J⁻¹ i m * J m (σ 0)) * (Equiv.Perm.sign σ : ℝ) *
            (J.det * ((Equiv.Perm.sign ρ : ℝ) * ((∑ q : Fin 4, J q (σ 1) * P₁ q (ρ 0) (ρ 1)) *
              ∑ u : Fin 4, ∑ v : Fin 4, J u (σ 2) * J v (σ 3) * R₁ u v (ρ 2) (ρ 3)))) =
            J.det * ((Equiv.Perm.sign ρ : ℝ) * ((Equiv.Perm.sign σ : ℝ) *
              ∑ m : Fin 4, ∑ q : Fin 4, ∑ u : Fin 4, ∑ v : Fin 4,
                J m (σ 0) * J q (σ 1) * J u (σ 2) * J v (σ 3) * (J⁻¹ i m * P₁ q (ρ 0) (ρ 1) * R₁ u v (ρ 2) (ρ 3)))) := by
          have h1 : (∑ m : Fin 4, J⁻¹ i m * J m (σ 0)) * (Equiv.Perm.sign σ : ℝ) *
              (J.det * ((Equiv.Perm.sign ρ : ℝ) * ((∑ q : Fin 4, J q (σ 1) * P₁ q (ρ 0) (ρ 1)) *
                ∑ u : Fin 4, ∑ v : Fin 4, J u (σ 2) * J v (σ 3) * R₁ u v (ρ 2) (ρ 3)))) =
              ∑ m : Fin 4, (J⁻¹ i m * J m (σ 0)) * (Equiv.Perm.sign σ : ℝ) *
                (J.det * ((Equiv.Perm.sign ρ : ℝ) * ((∑ q : Fin 4, J q (σ 1) * P₁ q (ρ 0) (ρ 1)) *
                  ∑ u : Fin 4, ∑ v : Fin 4, J u (σ 2) * J v (σ 3) * R₁ u v (ρ 2) (ρ 3)))) := by
            rw [Finset.sum_mul, Finset.sum_mul]
          rw [h1]
          conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          have h2 : (J⁻¹ i m * J m (σ 0)) * (Equiv.Perm.sign σ : ℝ) *
              (J.det * ((Equiv.Perm.sign ρ : ℝ) * ((∑ q : Fin 4, J q (σ 1) * P₁ q (ρ 0) (ρ 1)) *
                ∑ u : Fin 4, ∑ v : Fin 4, J u (σ 2) * J v (σ 3) * R₁ u v (ρ 2) (ρ 3)))) =
              ∑ q : Fin 4, (J⁻¹ i m * J m (σ 0)) * (Equiv.Perm.sign σ : ℝ) *
                (J.det * ((Equiv.Perm.sign ρ : ℝ) * ((J q (σ 1) * P₁ q (ρ 0) (ρ 1)) *
                  ∑ u : Fin 4, ∑ v : Fin 4, J u (σ 2) * J v (σ 3) * R₁ u v (ρ 2) (ρ 3)))) := by
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          rw [h2]
          conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          conv_lhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          conv_lhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by ring
        exact hexp4
      simp_rw [hsw]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => by rw [Finset.mul_sum, Finset.mul_sum]
    rw [houter]
    simp_rw [permSum4_linear_pullback J]
    unfold permSum4
    have hRHS_rew : (∑ m : Fin 4, J⁻¹ i m *
        ∑ σ : Equiv.Perm (Fin 4), if σ 0 = m then
          ∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign ρ : ℝ) *
            P₁ (σ 1) (ρ 0) (ρ 1) * R₁ (σ 2) (σ 3) (ρ 2) (ρ 3) else 0) =
        ∑ σ : Equiv.Perm (Fin 4), ∑ ρ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign ρ : ℝ) *
            (J⁻¹ i (σ 0) * P₁ (σ 1) (ρ 0) (ρ 1) * R₁ (σ 2) (σ 3) (ρ 2) (ρ 3)) := by
      have h1 : ∀ m : Fin 4, J⁻¹ i m * (∑ σ : Equiv.Perm (Fin 4), if σ 0 = m then
            ∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign ρ : ℝ) *
              P₁ (σ 1) (ρ 0) (ρ 1) * R₁ (σ 2) (σ 3) (ρ 2) (ρ 3) else 0) =
          ∑ σ : Equiv.Perm (Fin 4), if σ 0 = m then
            J⁻¹ i (σ 0) * ∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign ρ : ℝ) *
              P₁ (σ 1) (ρ 0) (ρ 1) * R₁ (σ 2) (σ 3) (ρ 2) (ρ 3) else 0 := by
        intro m; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by split_ifs with h <;> simp [h]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_eq_single (σ 0)]
      · simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ => by ring
      · intro m _ hm; simp [Ne.symm hm]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have hLHS_rew : J.det * (∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign ρ : ℝ) * (J.det *
          ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
            (J⁻¹ i (σ 0) * P₁ (σ 1) (ρ 0) (ρ 1) * R₁ (σ 2) (σ 3) (ρ 2) (ρ 3)))) =
        J.det ^ 2 * ∑ σ : Equiv.Perm (Fin 4), ∑ ρ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign ρ : ℝ) *
            (J⁻¹ i (σ 0) * P₁ (σ 1) (ρ 0) (ρ 1) * R₁ (σ 2) (σ 3) (ρ 2) (ρ 3)) := by
      have hcomm : (∑ σ : Equiv.Perm (Fin 4), ∑ ρ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign ρ : ℝ) *
              (J⁻¹ i (σ 0) * P₁ (σ 1) (ρ 0) (ρ 1) * R₁ (σ 2) (σ 3) (ρ 2) (ρ 3))) =
          ∑ ρ : Equiv.Perm (Fin 4), ∑ σ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign ρ : ℝ) *
              (J⁻¹ i (σ 0) * P₁ (σ 1) (ρ 0) (ρ 1) * R₁ (σ 2) (σ 3) (ρ 2) (ρ 3)) := Finset.sum_comm
      rw [hcomm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by ring
    dsimp only [P₁, R₁] at hRHS_rew hLHS_rew ⊢
    rw [hLHS_rew, ← hRHS_rew]
  rw [hsum_eq, hdet2, mul_inv]
  have hJ2 : (J.det ^ 2)⁻¹ * J.det ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hJ)
  calc (J.det ^ 2)⁻¹ * (G₁ t₀ (τ y₀)).det⁻¹ *
        (J.det ^ 2 * ∑ m : Fin 4, J⁻¹ i m * ∑ σ : Equiv.Perm (Fin 4),
          if σ 0 = m then ∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign ρ : ℝ) *
            (∑ p : Fin 4, G₁ t₀ (τ y₀) p (ρ 1) * deltaChristoffel G₁ t₀ (τ y₀) p (σ 1) (ρ 0)) *
            curvatureCovariant (G₁ t₀) (τ y₀) (vec4 (σ 2) (σ 3) (ρ 2) (ρ 3)) else 0)
      = ((J.det ^ 2)⁻¹ * J.det ^ 2) * ∑ m : Fin 4, J⁻¹ i m *
          ((G₁ t₀ (τ y₀)).det⁻¹ * ∑ σ : Equiv.Perm (Fin 4),
            if σ 0 = m then ∑ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign ρ : ℝ) *
              (∑ p : Fin 4, G₁ t₀ (τ y₀) p (ρ 1) * deltaChristoffel G₁ t₀ (τ y₀) p (σ 1) (ρ 0)) *
              curvatureCovariant (G₁ t₀) (τ y₀) (vec4 (σ 2) (σ 3) (ρ 2) (ρ 3)) else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
    _ = _ := by rw [hJ2, one_mul]

end VariationalIdentity


-- Part D: Manifold Riemannian metrics, chart pullbacks, rescaling, convex paths,
-- partition of unity change-of-variables, divergence theorem, Gauss-Bonnet invariance,
-- and final proof of OMA.solution : OMA.R_arxiv_2103_05659_R1_H1_R1.H2.

section ManifoldIntegration

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace M] [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]

/-- Smoothness and strict positive definiteness of `chartMetric g q` on `(chartAt Coordinates q).target`. -/
private lemma chartMetric_isSmoothMetricAt (g : SmoothMetric M) (q : M) {z : Coordinates}
    (hz : z ∈ (chartAt Coordinates q).target) :
    IsSmoothMetricAt (chartMetric g q) z := by
  let φ := chartAt Coordinates q
  have hsymm : ∀ y, (chartMetric g q y).IsSymm := fun y => by
    ext i j; exact g.symm _ _ _
  -- Positive definiteness: `mfderiv φ.symm z` is injective!
  have hpd : (chartMetric g q z).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsymm z) ?_
    intro x hx
    let inv := φ.symm
    let D := mfderiv (𝓡 4) (𝓡 4) inv z
    let w : Coordinates := ∑ i : Fin 4, x i • basisVec i
    have hw_ne : w ≠ 0 := by
      intro h0
      apply hx
      ext j
      have hw_eq : w = (EuclideanSpace.equiv (Fin 4) ℝ).symm x := by
        simpa [w] using (coord_eq_sum_basis ((EuclideanSpace.equiv (Fin 4) ℝ).symm x)).symm
      rw [hw_eq] at h0
      have hj := congrArg (fun v : Coordinates => v j) h0
      simpa using hj
    have hD_inj : Function.Injective D := by
      have hinv_md : MDifferentiableAt (𝓡 4) (𝓡 4) φ.symm z :=
        ((contMDiffOn_chart_symm (I := 𝓡 4) (H := Coordinates) (n := ∞) (x := q) z hz).contMDiffAt
          (φ.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
      have hφ_md : MDifferentiableAt (𝓡 4) (𝓡 4) φ (φ.symm z) :=
        ((contMDiffOn_chart (I := 𝓡 4) (H := Coordinates) (n := ∞) (x := q) (φ.symm z) (φ.map_target hz)).contMDiffAt
          (φ.open_source.mem_nhds (φ.map_target hz))).mdifferentiableAt (by simp)
      have hcomp_eq : (φ ∘ φ.symm) =ᶠ[𝓝 z] id := by
        filter_upwards [φ.open_target.mem_nhds hz] with y hy
        exact φ.right_inv hy
      have hmf1 : (mfderiv (𝓡 4) (𝓡 4) φ (φ.symm z)).comp D = mfderiv (𝓡 4) (𝓡 4) (φ ∘ φ.symm) z :=
        (mfderiv_comp z hφ_md hinv_md).symm
      have hmf2 : mfderiv (𝓡 4) (𝓡 4) (φ ∘ φ.symm) z = mfderiv (𝓡 4) (𝓡 4) id z := hcomp_eq.mfderiv_eq
      have hmf : (mfderiv (𝓡 4) (𝓡 4) φ (φ.symm z)).comp D = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 4) z) :=
        hmf1.trans (hmf2.trans mfderiv_id)
      intro u₁ u₂ hu
      have h1 := congrArg (fun v => mfderiv (𝓡 4) (𝓡 4) φ (φ.symm z) v) hu
      have h2 : (mfderiv (𝓡 4) (𝓡 4) φ (φ.symm z)) (D u₁) = u₁ := congrArg (fun L => L u₁) hmf
      have h3 : (mfderiv (𝓡 4) (𝓡 4) φ (φ.symm z)) (D u₂) = u₂ := congrArg (fun L => L u₂) hmf
      rw [← h2, ← h3, h1]
    have hDv_ne : D w ≠ 0 := by
      intro h0
      have h0' : D w = D (0 : TangentSpace (𝓡 4) z) := by rw [h0, map_zero]
      exact hw_ne (hD_inj h0')
    have hquad : star x ⬝ᵥ (chartMetric g q z).mulVec x = g.inner (inv z) (D w) (D w) := by
      have hDw : D w = ∑ i : Fin 4, x i • D (basisVec i) :=
        (map_sum D (fun i : Fin 4 => x i • (basisVec i : TangentSpace (𝓡 4) z)) Finset.univ).trans
          (Finset.sum_congr rfl fun i _ => map_smul D (x i) (basisVec i))
      rw [hDw, map_sum]
      simp only [map_smul, ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul',
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum]
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, chartMetric, basisVec]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [g.symm (inv z) (D (EuclideanSpace.single j 1)) (D (EuclideanSpace.single i 1))]
      dsimp only [inv, D, φ]; ring
    rw [hquad]
    exact g.pos (inv z) (D w) hDv_ne
  -- Smoothness: `tangentMap` of `φ.symm` applied to `basisVec i` is `ContMDiffAt`, then apply `ContMDiffAt.inner_bundle`!
  have hcd : ∀ y ∈ φ.target, ∀ i j : Fin 4, ContDiffAt ℝ ∞ (fun w => chartMetric g q w i j) y := by
    intro y hy i j
    haveI : IsManifold (𝓡 4) (∞ + 1) M := by simpa using ‹IsManifold (𝓡 4) ∞ M›
    letI : RiemannianBundle (TangentSpace (𝓡 4) (M := M)) := ⟨g.toRiemannianMetric⟩
    have htan : ContMDiffOn (𝓡 4).tangent (𝓡 4).tangent ∞
        (tangentMapWithin (𝓡 4) (𝓡 4) φ.symm φ.target) (π Coordinates (TangentSpace (𝓡 4)) ⁻¹' φ.target) :=
      (contMDiffOn_chart_symm (I := 𝓡 4) (H := Coordinates) (x := q)).contMDiffOn_tangentMapWithin
        (m := ∞) le_rfl φ.open_target.uniqueMDiffOn
    have hvec : ∀ k : Fin 4,
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun w => TotalSpace.mk' Coordinates (φ.symm w) (mfderiv (𝓡 4) (𝓡 4) φ.symm w (basisVec k))) y := by
      intro k
      let sec : Coordinates → TangentBundle (𝓡 4) Coordinates := fun w => TotalSpace.mk' Coordinates w (basisVec k)
      have hsec : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ sec y := by
        refine (contMDiffAt_section (IB := 𝓡 4) (F := Coordinates) (E := TangentSpace (𝓡 4)) y).mpr ?_
        have heq_triv : (fun x : Coordinates => (trivializationAt Coordinates (TangentSpace (𝓡 4)) y ⟨x, basisVec k⟩).2) =
            fun _ => basisVec k := by
          funext x
          rw [TangentBundle.trivializationAt_apply]
          have hcomp : ((chartAt Coordinates y).extend (𝓡 4) ∘ ((chartAt Coordinates x).extend (𝓡 4)).symm) = id := by
            funext w
            simp [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
              chartAt_self_eq, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm]
          have hrange : Set.range (𝓡 4) = Set.univ := by simp
          rw [hcomp, hrange, fderivWithin_univ, fderiv_id, ContinuousLinearMap.id_apply]
        rw [heq_triv]
        exact contMDiffAt_const
      have hopen : IsOpen (π Coordinates (TangentSpace (𝓡 4) (M := Coordinates)) ⁻¹' φ.target) :=
        φ.open_target.preimage (FiberBundle.continuous_proj Coordinates (TangentSpace (𝓡 4) (M := Coordinates)))
      have htan_at : ContMDiffAt (𝓡 4).tangent (𝓡 4).tangent ∞
          (tangentMapWithin (𝓡 4) (𝓡 4) φ.symm φ.target) (sec y) :=
        (htan (sec y) hy).contMDiffAt (hopen.mem_nhds hy)
      have hcomp := htan_at.comp y hsec
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [φ.open_target.mem_nhds hy] with w hw
      simp only [Function.comp_apply, sec, tangentMapWithin]
      congr 1
      exact congrArg (fun L => L (basisVec k))
        (mfderivWithin_eq_mfderiv (φ.open_target.uniqueMDiffOn w hw)
          (((contMDiffOn_chart_symm (I := 𝓡 4) (H := Coordinates) (n := ∞) (x := q) w hw).contMDiffAt
            (φ.open_target.mem_nhds hw)).mdifferentiableAt (by simp))).symm
    have hinner : ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (fun w => chartMetric g q w i j) y :=
      (hvec i).inner_bundle (hvec j)
    exact contMDiffAt_iff_contDiffAt.mp hinner
  exact ⟨hcd z hz, Filter.eventually_of_mem (φ.open_target.mem_nhds hz) fun y hy => ⟨hsymm y, hcd y hy⟩, hpd⟩

/-- Transition pullback identity for `chartMetric` across overlapping charts. -/
private lemma chartMetric_transition_pullback (g : SmoothMetric M) (q₁ q₂ : M) {x : M}
    (hx₁ : x ∈ (chartAt Coordinates q₁).source) (hx₂ : x ∈ (chartAt Coordinates q₂).source) :
    let φ₁ := chartAt Coordinates q₁
    let φ₂ := chartAt Coordinates q₂
    let τ : Coordinates → Coordinates := fun y => φ₁ (φ₂.symm y)
    (∀ᶠ y in 𝓝 (φ₂ x), ContDiffAt ℝ ∞ τ y) ∧
    (jacobianMat τ (φ₂ x)).det ≠ 0 ∧
    (∀ᶠ y in 𝓝 (φ₂ x),
      chartMetric g q₂ y = (jacobianMat τ y)ᵀ * chartMetric g q₁ (τ y) * jacobianMat τ y) := by
  intro φ₁ φ₂ τ
  let y₀ := φ₂ x
  have hy₀ : y₀ ∈ φ₂.target := φ₂.map_source hx₂
  have hcont_inv : ContinuousAt φ₂.symm y₀ :=
    φ₂.continuousOn_invFun.continuousAt (φ₂.open_target.mem_nhds hy₀)
  have hmem1 : ∀ᶠ y in 𝓝 y₀, φ₂.symm y ∈ φ₁.source := by
    refine hcont_inv.eventually (φ₁.open_source.mem_nhds ?_)
    simpa [y₀, φ₂.left_inv hx₂] using hx₁
  have hτ_cd_ev : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ τ y := by
    filter_upwards [φ₂.open_target.mem_nhds hy₀, hmem1] with y hy hy1
    have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ φ₂.symm y :=
      (contMDiffOn_chart_symm (I := 𝓡 4) (H := Coordinates) (x := q₂) y hy).contMDiffAt
        (φ₂.open_target.mem_nhds hy)
    have h2 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ φ₁ (φ₂.symm y) :=
      (contMDiffOn_chart (I := 𝓡 4) (H := Coordinates) (x := q₁) _ hy1).contMDiffAt
        (φ₁.open_source.mem_nhds hy1)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp y h1)
  have hτ_cd : ContDiffAt ℝ ∞ τ y₀ := hτ_cd_ev.self_of_nhds
  -- Local inverse `σ = φ₂ ∘ φ₁.symm` shows `(jacobianMat τ y₀)` is invertible!
  let σ : Coordinates → Coordinates := fun z => φ₂ (φ₁.symm z)
  have hτy₀ : τ y₀ = φ₁ x := by simp [τ, y₀, φ₂.left_inv hx₂]
  have hσ_cd : ContDiffAt ℝ ∞ σ (τ y₀) := by
    have hz₀ : τ y₀ ∈ φ₁.target := by rw [hτy₀]; exact φ₁.map_source hx₁
    have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ φ₁.symm (τ y₀) :=
      (contMDiffOn_chart_symm (I := 𝓡 4) (H := Coordinates) (x := q₁) _ hz₀).contMDiffAt
        (φ₁.open_target.mem_nhds hz₀)
    have h2 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ φ₂ (φ₁.symm (τ y₀)) := by
      have hx' : φ₁.symm (τ y₀) ∈ φ₂.source := by rw [hτy₀, φ₁.left_inv hx₁]; exact hx₂
      exact (contMDiffOn_chart (I := 𝓡 4) (H := Coordinates) (x := q₂) _ hx').contMDiffAt
        (φ₂.open_source.mem_nhds hx')
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp (τ y₀) h1)
  have hdet_ne : (jacobianMat τ y₀).det ≠ 0 := by
    have hστ : (σ ∘ τ) =ᶠ[𝓝 y₀] id := by
      filter_upwards [φ₂.open_target.mem_nhds hy₀, hmem1] with y hy hy1
      simp only [Function.comp_apply, σ, τ, id_eq, φ₁.left_inv hy1, φ₂.right_inv hy]
    have hfd : (fderiv ℝ σ (τ y₀)).comp (fderiv ℝ τ y₀) = ContinuousLinearMap.id ℝ Coordinates := by
      rw [← fderiv_comp y₀ (hσ_cd.differentiableAt (by simp)) (hτ_cd.differentiableAt (by simp)),
        hστ.fderiv_eq, fderiv_id]
    have hmul : jacobianMat σ (τ y₀) * jacobianMat τ y₀ = 1 := by
      ext r c
      have h1 := congrArg (fun L => (L (basisVec c)) r) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Matrix.mul_apply,
        jacobianMat] at h1 ⊢
      conv_lhs at h1 => rw [coord_eq_sum_basis (fderiv ℝ τ y₀ (basisVec c))]
      simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul] at h1
      have hid : (basisVec c) r = (1 : Matrix (Fin 4) (Fin 4) ℝ) r c := by
        simp [basisVec, PiLp.single_apply, Matrix.one_apply, eq_comm]
      rw [hid] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => by ring
    intro h0
    have h1 : (jacobianMat σ (τ y₀) * jacobianMat τ y₀).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    rw [hmul, Matrix.det_one] at h1
    exact one_ne_zero h1
  -- Chain rule for `chartMetric g q₂ y`:
  have hrel : ∀ᶠ y in 𝓝 y₀,
      chartMetric g q₂ y = (jacobianMat τ y)ᵀ * chartMetric g q₁ (τ y) * jacobianMat τ y := by
    have hcont : ContinuousAt φ₂.symm y₀ := φ₂.continuousOn_invFun.continuousAt (φ₂.open_target.mem_nhds hy₀)
    have hmem1 : ∀ᶠ y in 𝓝 y₀, φ₂.symm y ∈ φ₁.source := by
      refine hcont.eventually (φ₁.open_source.mem_nhds ?_)
      simpa [y₀, φ₂.left_inv hx₂] using hx₁
    filter_upwards [φ₂.open_target.mem_nhds hy₀, hmem1, hτ_cd_ev] with y hy hy1 hτy
    have hcomp_eq : φ₂.symm =ᶠ[𝓝 y] (φ₁.symm ∘ τ) := by
      have hcy : ContinuousAt φ₂.symm y := φ₂.continuousOn_invFun.continuousAt (φ₂.open_target.mem_nhds hy)
      filter_upwards [hcy.eventually (φ₁.open_source.mem_nhds hy1)] with w hw
      simp [Function.comp_apply, τ, φ₁.left_inv hw]
    have hτy_tgt : τ y ∈ φ₁.target := φ₁.map_source hy1
    have hφ₁s_md : MDifferentiableAt (𝓡 4) (𝓡 4) φ₁.symm (τ y) :=
      ((contMDiffOn_chart_symm (I := 𝓡 4) (H := Coordinates) (n := ∞) (x := q₁) _ hτy_tgt).contMDiffAt
        (φ₁.open_target.mem_nhds hτy_tgt)).mdifferentiableAt (by simp)
    have hτy_md : MDifferentiableAt (𝓡 4) (𝓡 4) τ y :=
      (contMDiffAt_iff_contDiffAt.mpr hτy).mdifferentiableAt (by simp)
    have hD_eq : mfderiv (𝓡 4) (𝓡 4) φ₂.symm y =
        (mfderiv (𝓡 4) (𝓡 4) φ₁.symm (τ y)).comp (fderiv ℝ τ y) := by
      have h1 : mfderiv (𝓡 4) (𝓡 4) φ₂.symm y = mfderiv (𝓡 4) (𝓡 4) (φ₁.symm ∘ τ) y := hcomp_eq.mfderiv_eq
      rw [h1, mfderiv_comp y hφ₁s_md hτy_md, mfderiv_eq_fderiv]; rfl
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    simp only [chartMetric]
    change g.inner (φ₂.symm y) (mfderiv (𝓡 4) (𝓡 4) φ₂.symm y (basisVec i))
      (mfderiv (𝓡 4) (𝓡 4) φ₂.symm y (basisVec j)) = _
    rw [hD_eq, show φ₂.symm y = φ₁.symm (τ y) from (φ₁.left_inv hy1).symm]
    change g.inner (φ₁.symm (τ y))
        (mfderiv (𝓡 4) (𝓡 4) φ₁.symm (τ y) (fderiv ℝ τ y (basisVec i)))
        (mfderiv (𝓡 4) (𝓡 4) φ₁.symm (τ y) (fderiv ℝ τ y (basisVec j))) = _
    have hvi : fderiv ℝ τ y (basisVec i) = ∑ r : Fin 4, (fderiv ℝ τ y (basisVec i)) r • basisVec r :=
      coord_eq_sum_basis _
    have hvj : fderiv ℝ τ y (basisVec j) = ∑ s : Fin 4, (fderiv ℝ τ y (basisVec j)) s • basisVec s :=
      coord_eq_sum_basis _
    let L : Coordinates →L[ℝ] TangentSpace (𝓡 4) (φ₁.symm (τ y)) :=
      mfderiv (𝓡 4) (𝓡 4) φ₁.symm (τ y)
    have hDi : L (fderiv ℝ τ y (basisVec i)) =
        ∑ r : Fin 4, (fderiv ℝ τ y (basisVec i)) r • L (basisVec r) := by
      conv_lhs => rw [hvi]
      rw [map_sum]
      exact Finset.sum_congr rfl fun r _ => map_smul L _ _
    have hDj : L (fderiv ℝ τ y (basisVec j)) =
        ∑ s : Fin 4, (fderiv ℝ τ y (basisVec j)) s • L (basisVec s) := by
      conv_lhs => rw [hvj]
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => map_smul L _ _
    change g.inner (φ₁.symm (τ y)) (L (fderiv ℝ τ y (basisVec i))) (L (fderiv ℝ τ y (basisVec j))) = _
    rw [hDi, hDj]
    simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul',
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, jacobianMat, basisVec]
    dsimp only [L, φ₁]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => mul_comm _ _
  exact ⟨hτ_cd_ev, hdet_ne, hrel⟩

/-- Scaling a smooth Riemannian metric by `c > 0`. -/
private def scaleSmoothMetric (c : ℝ) (hc : 0 < c) (g : SmoothMetric M) : SmoothMetric M where
  inner b := c • g.inner b
  symm b v w := by simp [g.symm b v w]
  pos b v hv := mul_pos hc (g.pos b v hv)
  isVonNBounded b := by
    let S₁ : Set (TangentSpace (𝓡 4) b) := {v | g.inner b v v < 1}
    have hsub : {v : TangentSpace (𝓡 4) b | (c • g.inner b) v v < 1} ⊆
        ((Real.sqrt c)⁻¹ • ContinuousLinearMap.id ℝ (TangentSpace (𝓡 4) b)) '' S₁ := by
      intro v hv
      simp only [Set.mem_setOf_eq, ContinuousLinearMap.smul_apply, smul_eq_mul] at hv
      refine ⟨Real.sqrt c • v, ?_, ?_⟩
      · simp only [S₁, Set.mem_setOf_eq, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
        have hsq : Real.sqrt c * (Real.sqrt c * g.inner b v v) = c * g.inner b v v := by
          rw [← mul_assoc, Real.mul_self_sqrt hc.le]
        linarith
      · simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_smul,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne', one_smul]
    exact ((g.isVonNBounded b).image ((Real.sqrt c)⁻¹ • ContinuousLinearMap.id ℝ _)).subset hsub
  contMDiff := by
    intro b
    have hg := g.contMDiff b
    rw [contMDiffAt_section] at hg ⊢
    have hsm := (contMDiffAt_const (I := 𝓡 4) (I' := 𝓘(ℝ, ℝ)) (c := c)).smul hg
    refine hsm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]

/-- Smooth convex interpolation `g_t = (1 - α(t)) g₀ + α(t) g₁` with `α(t) = (1 - cos t) / 2 ∈ [0, 1]`. -/
private def interpAlpha (t : ℝ) : ℝ := (1 - Real.cos t) / 2

private lemma interpAlpha_mem_Icc (t : ℝ) : interpAlpha t ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := Real.neg_one_le_cos t
  have h2 := Real.cos_le_one t
  unfold interpAlpha; constructor <;> linarith

private def convexSmoothMetric (g₀ g₁ : SmoothMetric M) (t : ℝ) : SmoothMetric M where
  inner b := (1 - interpAlpha t) • g₀.inner b + interpAlpha t • g₁.inner b
  symm b v w := by simp [g₀.symm b v w, g₁.symm b v w]
  pos b v hv := by
    have ⟨ha0, ha1⟩ := interpAlpha_mem_Icc t
    have h0 := g₀.pos b v hv
    have h1 := g₁.pos b v hv
    have hm : 0 < min (g₀.inner b v v) (g₁.inner b v v) := lt_min h0 h1
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    nlinarith [min_le_left (g₀.inner b v v) (g₁.inner b v v), min_le_right (g₀.inner b v v) (g₁.inner b v v)]
  isVonNBounded b := by
    have ⟨ha0, ha1⟩ := interpAlpha_mem_Icc t
    by_cases h0 : 0 < 1 - interpAlpha t
    · have hsub : {v : TangentSpace (𝓡 4) b |
          ((1 - interpAlpha t) • g₀.inner b + interpAlpha t • g₁.inner b) v v < 1} ⊆
          {v : TangentSpace (𝓡 4) b | ((scaleSmoothMetric (1 - interpAlpha t) h0 g₀).inner b) v v < 1} := by
        intro v hv
        simp only [Set.mem_setOf_eq, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          smul_eq_mul, scaleSmoothMetric] at hv ⊢
        have h1nn : 0 ≤ g₁.inner b v v := by
          by_cases hv0 : v = 0
          · subst hv0; simp
          · exact (g₁.pos b v hv0).le
        nlinarith
      exact ((scaleSmoothMetric (1 - interpAlpha t) h0 g₀).isVonNBounded b).subset hsub
    · have h1pos : 0 < interpAlpha t := by linarith
      have hsub : {v : TangentSpace (𝓡 4) b |
          ((1 - interpAlpha t) • g₀.inner b + interpAlpha t • g₁.inner b) v v < 1} ⊆
          {v : TangentSpace (𝓡 4) b | ((scaleSmoothMetric (interpAlpha t) h1pos g₁).inner b) v v < 1} := by
        intro v hv
        simp only [Set.mem_setOf_eq, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          smul_eq_mul, scaleSmoothMetric] at hv ⊢
        have h0nn : 0 ≤ g₀.inner b v v := by
          by_cases hv0 : v = 0
          · subst hv0; simp
          · exact (g₀.pos b v hv0).le
        nlinarith
      exact ((scaleSmoothMetric (interpAlpha t) h1pos g₁).isVonNBounded b).subset hsub
  contMDiff := by
    intro b
    have hg₀ := g₀.contMDiff b
    have hg₁ := g₁.contMDiff b
    rw [contMDiffAt_section] at hg₀ hg₁ ⊢
    have hsm₀ := (contMDiffAt_const (I := 𝓡 4) (I' := 𝓘(ℝ, ℝ)) (c := 1 - interpAlpha t)).smul hg₀
    have hsm₁ := (contMDiffAt_const (I := 𝓡 4) (I' := 𝓘(ℝ, ℝ)) (c := interpAlpha t)).smul hg₁
    refine (hsm₀.add hsm₁).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]

private lemma chartMetric_scale (c : ℝ) (hc : 0 < c) (g : SmoothMetric M) (q : M) (z : Coordinates) :
    chartMetric (scaleSmoothMetric c hc g) q z = c • chartMetric g q z := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [chartMetric, scaleSmoothMetric, ContinuousLinearMap.smul_apply, smul_eq_mul]

private lemma chartMetric_convex (g₀ g₁ : SmoothMetric M) (t : ℝ) (q : M) (z : Coordinates) :
    chartMetric (convexSmoothMetric g₀ g₁ t) q z =
      (1 - interpAlpha t) • chartMetric g₀ q z + interpAlpha t • chartMetric g₁ q z := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [chartMetric, convexSmoothMetric, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- Compactly supported `C¹` vector field on `Coordinates` has zero integral divergence. -/
private lemma divergence_integral_zero (f : Fin 4 → Coordinates → ℝ)
    (hcd : ∀ i, ContDiff ℝ 1 (f i)) (hcs : ∀ i, HasCompactSupport (f i)) :
    ∫ z : Coordinates, ∑ i : Fin 4, coordinateDerivative i (f i) z = 0 := by
  -- Find `R > 0` such that `tsupport (f i) ⊆ closedBall 0 R` for all `i : Fin 4`.
  have hbd : ∃ R : ℝ, 0 < R ∧ ∀ i : Fin 4, ∀ z : Coordinates, R < ‖z‖ → f i z = 0 := by
    have hfin : ∀ i : Fin 4, ∃ r : ℝ, 0 < r ∧ tsupport (f i) ⊆ Metric.closedBall 0 r := fun i => by
      obtain ⟨r, hr⟩ := (hcs i).isBounded.subset_closedBall (0 : Coordinates)
      exact ⟨max r 1, by positivity, hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
    choose r hrpos hrsub using hfin
    let R : ℝ := Finset.univ.sup' Finset.univ_nonempty r
    have hRpos : 0 < R := lt_of_lt_of_le (hrpos 0) (Finset.le_sup' r (Finset.mem_univ 0))
    refine ⟨R, hRpos, fun i z hz => ?_⟩
    by_contra hne
    have hmem : z ∈ Metric.closedBall (0 : Coordinates) (r i) := hrsub i (subset_tsupport (f i) hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hle : r i ≤ R := Finset.le_sup' r (Finset.mem_univ i)
    linarith
  rcases hbd with ⟨R, hRpos, hf0⟩
  let eL : Coordinates ≃L[ℝ] (Fin 4 → ℝ) := EuclideanSpace.equiv (Fin 4) ℝ
  let g : Fin 4 → (Fin 4 → ℝ) → ℝ := fun i x => f i (eL.symm x)
  have hg_cd : ∀ i : Fin 4, ContDiff ℝ 1 (g i) := fun i => (hcd i).comp eL.symm.contDiff
  have hvol_to : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).symm
  have hchange : (∫ z : Coordinates, ∑ i : Fin 4, coordinateDerivative i (f i) z) =
      ∫ x : Fin 4 → ℝ, ∑ i : Fin 4, fderiv ℝ (g i) x (Pi.single i 1) := by
    rw [← hvol_to.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : eL.symm (Pi.single i (1 : ℝ)) = basisVec i := by
      ext k; simp [eL, basisVec, Pi.single_apply, PiLp.single_apply]
    have hfd : fderiv ℝ (g i) x = (fderiv ℝ (f i) (eL.symm x)).comp eL.symm.toContinuousLinearMap :=
      (((hcd i).differentiable (by simp) (eL.symm x)).hasFDerivAt.comp x eL.symm.hasFDerivAt).fderiv
    have hme : (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)) x = eL.symm x := rfl
    rw [hme, hfd, ContinuousLinearMap.comp_apply]
    exact congrArg (fderiv ℝ (f i) (eL.symm x)) he.symm
  rw [hchange]
  let a : Fin 4 → ℝ := fun _ => -(R + 1)
  let b : Fin 4 → ℝ := fun _ => R + 1
  have hle : a ≤ b := fun _ => by dsimp [a, b]; linarith
  have hout : ∀ x : Fin 4 → ℝ, x ∉ Set.Icc a b → ∑ i : Fin 4, fderiv ℝ (g i) x (Pi.single i 1) = 0 := by
    intro x hx
    have hgt : R < ‖eL.symm x‖ := by
      by_contra hle'
      push Not at hle'
      apply hx
      constructor <;> intro k
      · have hk : |x k| ≤ ‖eL.symm x‖ := by simpa [eL] using PiLp.norm_apply_le (eL.symm x) k
        have := abs_le.mp (hk.trans hle')
        show -(R + 1) ≤ x k; linarith
      · have hk : |x k| ≤ ‖eL.symm x‖ := by simpa [eL] using PiLp.norm_apply_le (eL.symm x) k
        have := abs_le.mp (hk.trans hle')
        show x k ≤ R + 1; linarith
    refine Finset.sum_eq_zero fun i _ => ?_
    have hev : g i =ᶠ[𝓝 x] fun _ => 0 := by
      have hop : IsOpen {w : Coordinates | R < ‖w‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [eL.symm.continuous.continuousAt.eventually (hop.mem_nhds hgt)] with w hw
      exact hf0 i (eL.symm w) hw
    rw [hev.fderiv_eq, fderiv_const_apply]; simp
  have hint_eq : (∫ x : Fin 4 → ℝ, ∑ i : Fin 4, fderiv ℝ (g i) x (Pi.single i 1)) =
      ∫ x in Set.Icc a b, ∑ i : Fin 4, fderiv ℝ (g i) x (Pi.single i 1) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hout).symm
  rw [hint_eq]
  let F : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x i => g i x
  have hF_cd : ContDiff ℝ 1 F := contDiff_pi.mpr hg_cd
  have hF_deriv : ∀ (x : Fin 4 → ℝ) (i : Fin 4), fderiv ℝ F x (Pi.single i 1) i = fderiv ℝ (g i) x (Pi.single i 1) := by
    intro x i
    have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp x
      ((hF_cd.differentiable (by simp) x).hasFDerivAt)
    exact (congrArg (fun L => L (Pi.single i 1)) hcomp.fderiv).symm
  have hDF_eq : (fun x : Fin 4 → ℝ => ∑ i : Fin 4, fderiv ℝ (g i) x (Pi.single i 1)) =
      fun x => ∑ i : Fin 4, fderiv ℝ F x (Pi.single i 1) i := by
    ext x; exact Finset.sum_congr rfl fun i _ => (hF_deriv x i).symm
  rw [hDF_eq]
  have hDF_cont : Continuous (fun x : Fin 4 → ℝ => ∑ i : Fin 4, fderiv ℝ F x (Pi.single i 1) i) :=
    continuous_finset_sum _ fun i _ =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).continuous.comp
        ((hF_cd.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable a b hle
    F (fun x => fderiv ℝ F x) (∅ : Set (Fin 4 → ℝ)) Set.countable_empty
    hF_cd.continuous.continuousOn
    (fun x _ => (hF_cd.differentiable (by simp) x).hasFDerivAt)
    hDF_cont.integrableOn_Icc
  rw [hdiv]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hface_zero : ∀ (c : ℝ), |c| = R + 1 →
      ∀ x : Fin 3 → ℝ, F (i.insertNth c x) i = 0 := by
    intro c hc x
    refine hf0 i _ ?_
    have hk : |eL.symm (i.insertNth c x) i| ≤ ‖eL.symm (i.insertNth c x)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (eL.symm (i.insertNth c x)) i
    have hi : (eL.symm (i.insertNth c x)) i = c := by simp [eL]
    rw [hi, hc] at hk
    linarith
  have h1 : (∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (b i) x) i) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x _ =>
      hface_zero (b i) (by show |R + 1| = R + 1; exact abs_of_pos (by linarith)) x
  have h2 : (∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (a i) x) i) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x _ =>
      hface_zero (a i) (by show |-(R + 1)| = R + 1; rw [abs_neg, abs_of_pos (by linarith)]) x
  rw [h1, h2, sub_self]

/-- Pointwise sectional curvature bound by `√(curvatureNormSq G z)`. -/
private lemma sec_bound_by_curvatureNormSq {G : MetricCoefficients} {z : Coordinates}
    (h : IsSmoothMetricAt G z) (v w : Coordinates) :
    |∑ a : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      curvature G z a i j k * G z a l * v i * w j * w k * v l| ≤
      Real.sqrt (curvatureNormSq G z) *
        (metricPairing (G z) v v * metricPairing (G z) w w - (metricPairing (G z) v w)^2) := by
  rcases posDef_exists_factor h.2.2 with ⟨M, hM, hG_eq⟩
  have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  have hM_inv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
  let R (i j k l : Fin 4) : ℝ := curvatureCovariant G z (vec4 i j k l)
  let R' (i j k l : Fin 4) : ℝ :=
    ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
      M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l * R p q r s
  let v' : Fin 4 → ℝ := M.mulVec v
  let w' : Fin 4 → ℝ := M.mulVec w
  have hpair : ∀ x y : Coordinates, metricPairing (G z) x y = ∑ i : Fin 4, (M.mulVec x) i * (M.mulVec y) i := by
    intro x y
    unfold metricPairing
    have hdot : (∑ i : Fin 4, ∑ j : Fin 4, G z i j * x i * y j) = (fun i => x i) ⬝ᵥ (G z).mulVec (fun j => y j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hdot, hG_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rfl
  -- Check `∑ i j k l, R' i j k l * v' i * w' j * w' k * v' l = LHS`!
  have hLHS : (∑ a : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      curvature G z a i j k * G z a l * v i * w j * w k * v l) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, R' i j k l * v' i * w' j * w' k * v' l := by
    have hR_exp : (∑ a : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
        curvature G z a p q r * G z a s * v p * w q * w r * v s) =
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4, R p q r s * v p * w q * w r * v s := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
      simp only [R, curvatureCovariant, vec4, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hR_exp]
    have hMM : ∀ (x : Coordinates) (p : Fin 4), ∑ i : Fin 4, M⁻¹ p i * (M.mulVec x) i = x p := by
      intro x p
      have := congrFun (by rw [Matrix.mulVec_mulVec, hM_inv_mul, Matrix.one_mulVec] :
        M⁻¹.mulVec (M.mulVec (fun k => x k)) = fun k => x k) p
      simpa [Matrix.mulVec, dotProduct] using this
    symm
    calc (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, R' i j k l * v' i * w' j * w' k * v' l)
        = ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
            R p q r s * (∑ i, M⁻¹ p i * v' i) * (∑ j, M⁻¹ q j * w' j) *
              (∑ k, M⁻¹ r k * w' k) * (∑ l, M⁻¹ s l * v' l) := by
          trans (∑ I : Fin 4 → Fin 4, ∑ P : Fin 4 → Fin 4,
              M⁻¹ (P 0) (I 0) * M⁻¹ (P 1) (I 1) * M⁻¹ (P 2) (I 2) * M⁻¹ (P 3) (I 3) *
                R (P 0) (P 1) (P 2) (P 3) * v' (I 0) * w' (I 1) * w' (I 2) * v' (I 3))
          · rw [sum_fin4_fun (fun i j k l => ∑ P : Fin 4 → Fin 4,
                M⁻¹ (P 0) i * M⁻¹ (P 1) j * M⁻¹ (P 2) k * M⁻¹ (P 3) l *
                  R (P 0) (P 1) (P 2) (P 3) * v' i * w' j * w' k * v' l)]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            rw [sum_fin4_fun (fun p q r s => M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l *
              R p q r s * v' i * w' j * w' k * v' l)]
            simp only [R', Finset.sum_mul]
          · rw [Finset.sum_comm, sum_fin4_fun (fun p q r s => ∑ I : Fin 4 → Fin 4,
                M⁻¹ p (I 0) * M⁻¹ q (I 1) * M⁻¹ r (I 2) * M⁻¹ s (I 3) *
                  R p q r s * v' (I 0) * w' (I 1) * w' (I 2) * v' (I 3))]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
              Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            rw [sum_fin4_fun (fun i j k l => M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l *
              R p q r s * v' i * w' j * w' k * v' l)]
            have hexp : R p q r s * (∑ i, M⁻¹ p i * v' i) * (∑ j, M⁻¹ q j * w' j) *
                (∑ k, M⁻¹ r k * w' k) * (∑ l, M⁻¹ s l * v' l) =
                ∑ i, ∑ j, ∑ k, ∑ l, M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l *
                  R p q r s * v' i * w' j * w' k * v' l := by
              rw [mul_sum4]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
            exact hexp.symm
      _ = _ := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
              simp only [v', w', hMM]
  -- Rewrite `∑ R' i j k l * v' i * w' j * w' k * v' l = (1/4) ∑ R' i j k l * u(i,j) * u(l,k)` where `u(i,j) = v' i * w' j - v' j * w' i`!
  let u (i j : Fin 4) : ℝ := v' i * w' j - v' j * w' i
  have hR'1 : ∀ i j k l, R' i j k l = -R' j i k l := by
    intro i j k l; simp only [R', R, ← Finset.sum_neg_distrib]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [curvatureCovariant_antisymm_ij G z q p r s]; ring
  have hR'2 : ∀ i j k l, R' i j k l = -R' i j l k := by
    intro i j k l; simp only [R', R, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by rw [curvatureCovariant_antisymm_kl h p q s r]; ring
  have hu_eq : 4 * (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, R' i j k l * v' i * w' j * w' k * v' l) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, R' i j k l * u i j * u l k := by
    have h1 : (∑ i, ∑ j, ∑ k, ∑ l, R' i j k l * (v' i * w' j) * (v' l * w' k)) =
        ∑ i, ∑ j, ∑ k, ∑ l, R' i j k l * v' i * w' j * w' k * v' l := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have h2 : (∑ i, ∑ j, ∑ k, ∑ l, R' i j k l * (v' j * w' i) * (v' l * w' k)) =
        -(∑ i, ∑ j, ∑ k, ∑ l, R' i j k l * v' i * w' j * w' k * v' l) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => by rw [hR'1 j i k l]; ring
    have h3 : (∑ i, ∑ j, ∑ k, ∑ l, R' i j k l * (v' i * w' j) * (v' k * w' l)) =
        -(∑ i, ∑ j, ∑ k, ∑ l, R' i j k l * v' i * w' j * w' k * v' l) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => by rw [hR'2 i j l k]; ring
    have h4 : (∑ i, ∑ j, ∑ k, ∑ l, R' i j k l * (v' j * w' i) * (v' k * w' l)) =
        ∑ i, ∑ j, ∑ k, ∑ l, R' i j k l * v' i * w' j * w' k * v' l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
        rw [hR'1 j i l k, hR'2 i j l k]; ring
    have hexp : (∑ i, ∑ j, ∑ k, ∑ l, R' i j k l * u i j * u l k) =
        (∑ i, ∑ j, ∑ k, ∑ l, R' i j k l * (v' i * w' j) * (v' l * w' k)) -
        (∑ i, ∑ j, ∑ k, ∑ l, R' i j k l * (v' j * w' i) * (v' l * w' k)) -
        (∑ i, ∑ j, ∑ k, ∑ l, R' i j k l * (v' i * w' j) * (v' k * w' l)) +
        (∑ i, ∑ j, ∑ k, ∑ l, R' i j k l * (v' j * w' i) * (v' k * w' l)) := by
      simp_rw [u, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    linarith
  -- Cauchy-Schwarz on `Fin 4 → Fin 4`!
  have hCS : (∑ I : Fin 4 → Fin 4, R' (I 0) (I 1) (I 2) (I 3) * (u (I 0) (I 1) * u (I 3) (I 2)))^2 ≤
      (∑ I : Fin 4 → Fin 4, (R' (I 0) (I 1) (I 2) (I 3))^2) *
      (∑ I : Fin 4 → Fin 4, (u (I 0) (I 1) * u (I 3) (I 2))^2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hu_sq : (∑ I : Fin 4 → Fin 4, (u (I 0) (I 1) * u (I 3) (I 2))^2) =
      (2 * ((∑ i : Fin 4, (v' i)^2) * (∑ j : Fin 4, (w' j)^2) - (∑ i : Fin 4, v' i * w' i)^2))^2 := by
    rw [sum_fin4_fun (fun i j k l => (u i j * u l k)^2)]
    have hsep : (∑ i, ∑ j, ∑ k, ∑ l, (u i j * u l k)^2) = (∑ i, ∑ j, (u i j)^2)^2 := by
      rw [sq]
      have h1 : (∑ i, ∑ j, (u i j)^2) * (∑ l, ∑ k, (u l k)^2) =
          ∑ i, ∑ j, ∑ k, ∑ l, (u i j * u l k)^2 := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [← h1]
    rw [hsep]; congr 1
    have hlag : (∑ i : Fin 4, ∑ j : Fin 4, (v' i * w' j - v' j * w' i)^2) =
        2 * ((∑ i : Fin 4, (v' i)^2) * (∑ j : Fin 4, (w' j)^2) - (∑ i : Fin 4, v' i * w' i)^2) := by
      have hexp : ∀ i j : Fin 4, (v' i * w' j - v' j * w' i)^2 =
          (v' i)^2 * (w' j)^2 + (v' j)^2 * (w' i)^2 - 2 * ((v' i * w' i) * (v' j * w' j)) := fun _ _ => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum]; ring
    exact hlag
  have hnorm_eq : curvatureNormSq G z = ∑ I : Fin 4 → Fin 4, (R' (I 0) (I 1) (I 2) (I 3))^2 := by
    have hGinv : (G z)⁻¹ = M⁻¹ * (M⁻¹)ᵀ := by
      have hmul : (M⁻¹ * (M⁻¹)ᵀ) * G z = 1 := by
        rw [hG_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (M⁻¹)ᵀ, ← Matrix.transpose_mul,
          hM_mul_inv, Matrix.transpose_one, Matrix.one_mul, hM_inv_mul]
      exact Matrix.inv_eq_left_inv hmul
    have hGinv_ent : ∀ i j : Fin 4, (G z)⁻¹ i j = ∑ a : Fin 4, M⁻¹ i a * M⁻¹ j a := fun i j => by
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hGinv i) j
    rw [sum_fin4_fun (fun i j k l => (R' i j k l)^2)]
    -- Same calculation as in `pfaffianSum_eq_gaussBonnet`:
    have hRHS : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, (R' i j k l)^2) =
        ∑ I : Fin 4 → Fin 4, ∑ J : Fin 4 → Fin 4,
          (∏ m : Fin 4, ∑ a : Fin 4, M⁻¹ (I m) a * M⁻¹ (J m) a) *
            curvatureCovariant G z I * curvatureCovariant G z J := by
      have hsq : ∀ i j k l : Fin 4, (R' i j k l)^2 =
          ∑ I : Fin 4 → Fin 4, ∑ J : Fin 4 → Fin 4,
            (∏ m : Fin 4, M⁻¹ (I m) (vec4 i j k l m) * M⁻¹ (J m) (vec4 i j k l m)) *
              curvatureCovariant G z I * curvatureCovariant G z J := by
        intro i j k l
        have hvec : ∀ I : Fin 4 → Fin 4, vec4 (I 0) (I 1) (I 2) (I 3) = I := fun I => by
          ext m; fin_cases m <;> rfl
        have hR'I : R' i j k l = ∑ I : Fin 4 → Fin 4, (∏ m : Fin 4, M⁻¹ (I m) (vec4 i j k l m)) *
            curvatureCovariant G z I := by
          have hrew : (∑ I : Fin 4 → Fin 4, (∏ m : Fin 4, M⁻¹ (I m) (vec4 i j k l m)) * curvatureCovariant G z I) =
              ∑ I : Fin 4 → Fin 4, (M⁻¹ (I 0) i * M⁻¹ (I 1) j * M⁻¹ (I 2) k * M⁻¹ (I 3) l) *
                curvatureCovariant G z (vec4 (I 0) (I 1) (I 2) (I 3)) :=
            Finset.sum_congr rfl fun I _ => by rw [Fin.prod_univ_four, hvec I]; simp [vec4]
          rw [hrew, sum_fin4_fun (fun p q r s => M⁻¹ p i * M⁻¹ q j * M⁻¹ r k * M⁻¹ s l * curvatureCovariant G z (vec4 p q r s))]
        rw [sq, hR'I, Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => by rw [Finset.prod_mul_distrib]; ring
      simp_rw [hsq]
      rw [← sum_fin4_fun (fun i j k l => ∑ I : Fin 4 → Fin 4, ∑ J : Fin 4 → Fin 4,
          (∏ m : Fin 4, M⁻¹ (I m) (vec4 i j k l m) * M⁻¹ (J m) (vec4 i j k l m)) *
            curvatureCovariant G z I * curvatureCovariant G z J)]
      have hvec : ∀ K : Fin 4 → Fin 4, vec4 (K 0) (K 1) (K 2) (K 3) = K := fun K => by ext m; fin_cases m <;> rfl
      simp_rw [hvec]
      rw [Finset.sum_comm]
      have hsw2 : ∀ I : Fin 4 → Fin 4,
          (∑ K : Fin 4 → Fin 4, ∑ J : Fin 4 → Fin 4,
            (∏ m : Fin 4, M⁻¹ (I m) (K m) * M⁻¹ (J m) (K m)) * curvatureCovariant G z I * curvatureCovariant G z J) =
          ∑ J : Fin 4 → Fin 4, ∑ K : Fin 4 → Fin 4,
            (∏ m : Fin 4, M⁻¹ (I m) (K m) * M⁻¹ (J m) (K m)) * curvatureCovariant G z I * curvatureCovariant G z J :=
        fun _ => Finset.sum_comm
      simp_rw [hsw2]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul]; congr 2; rw [Fintype.prod_sum]
    rw [hRHS]; unfold curvatureNormSq
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by simp_rw [hGinv_ent]
  rw [hLHS, hpair v v, hpair w w, hpair v w]
  have harea_nn : 0 ≤ (∑ i : Fin 4, (v' i)^2) * (∑ j : Fin 4, (w' j)^2) - (∑ i : Fin 4, v' i * w' i)^2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v' w'
    linarith
  have hnorm_nn : 0 ≤ curvatureNormSq G z := by
    rw [hnorm_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← hnorm_eq, hu_sq] at hCS
  rw [sum_fin4_fun (fun i j k l => R' i j k l * (u i j * u l k))] at hCS
  have h4eq : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, R' i j k l * (u i j * u l k)) =
      4 * (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, R' i j k l * v' i * w' j * w' k * v' l) := by
    rw [hu_eq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [h4eq] at hCS
  let X := ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, R' i j k l * v' i * w' j * w' k * v' l
  let A := (∑ i : Fin 4, (v' i)^2) * (∑ j : Fin 4, (w' j)^2) - (∑ i : Fin 4, v' i * w' i)^2
  simp_rw [← sq]
  change |X| ≤ Real.sqrt (curvatureNormSq G z) * A
  have hX_sq : (2 * |X|)^2 ≤ (Real.sqrt (curvatureNormSq G z) * A)^2 := by
    have h1 : (4 * X)^2 ≤ curvatureNormSq G z * (2 * A)^2 := hCS
    have h2 : (Real.sqrt (curvatureNormSq G z) * A)^2 = curvatureNormSq G z * A^2 := by
      rw [mul_pow, Real.sq_sqrt hnorm_nn]
    rw [h2]
    nlinarith [sq_abs X]
  have h2le : 2 * |X| ≤ Real.sqrt (curvatureNormSq G z) * A := by
    have hnn : 0 ≤ Real.sqrt (curvatureNormSq G z) * A := mul_nonneg (Real.sqrt_nonneg _) harea_nn
    nlinarith [abs_nonneg X]
  linarith [abs_nonneg X]

-- Part D2: exists_unitSectional_metric, integrateMetric_eq_sum_partition,
-- integrateMetric_gaussBonnet_eq, and final proof of OMA.solution.

private lemma christoffel_scale {c : ℝ} (hc : 0 < c) {G : MetricCoefficients} {z : Coordinates}
    (hG : IsSmoothMetricAt G z) (a i j : Fin 4) :
    christoffel (fun y => c • G y) z a i j = christoffel G z a i j := by
  have hinv : (c • G z)⁻¹ = c⁻¹ • (G z)⁻¹ := by
    have hmul : (c⁻¹ • (G z)⁻¹) * (c • G z) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne')]
    exact Matrix.inv_eq_left_inv hmul
  have hd : ∀ m r s : Fin 4, coordinateDerivative m (fun y => (c • G y) r s) z =
      c * coordinateDerivative m (fun y => G y r s) z := fun m r s => by
    change coordinateDerivative m (fun y => c * G y r s) z = _
    exact coordDeriv_const_mul c ((hG.1 r s).differentiableAt (by simp))
  unfold christoffel
  rw [hinv]
  simp_rw [hd, Matrix.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  field_simp [hc.ne']

private lemma curvature_scale {c : ℝ} (hc : 0 < c) {G : MetricCoefficients} {z : Coordinates}
    (hG : IsSmoothMetricAt G z) (a i j k : Fin 4) :
    curvature (fun y => c • G y) z a i j k = curvature G z a i j k := by
  have hΓ_ev : ∀ u v w, (fun y => christoffel (fun w' => c • G w') y u v w) =ᶠ[𝓝 z]
      fun y => christoffel G y u v w := fun u v w => by
    filter_upwards [hG.eventually] with y hy
    exact christoffel_scale hc hy u v w
  unfold curvature
  rw [coordDeriv_congr (hΓ_ev a j k), coordDeriv_congr (hΓ_ev a i k)]
  simp_rw [christoffel_scale hc hG]

/-- Every compact smooth 4-manifold with a smooth metric `g` admits a rescaled metric `c • g`
    satisfying `HasUnitSectionalBound`. -/
private lemma exists_unitSectional_metric (g : SmoothMetric M) :
    ∃ g' : SmoothMetric M, HasUnitSectionalBound g' := by
  by_cases hMne : Nonempty M
  swap
  · exact ⟨g, fun y => (hMne ⟨y⟩).elim⟩
  haveI : Nonempty M := hMne
  -- For each `x ∈ M`, find an open neighborhood `U x ⊆ (chartAt Coordinates x).source` where
  -- `curvatureNormSq (chartMetric g x) (chartAt Coordinates x y) ≤ K x`.
  have hloc : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt Coordinates x).source ∧
      ∃ K : ℝ, 0 < K ∧ ∀ y ∈ U,
        Real.sqrt (curvatureNormSq (chartMetric g x) (chartAt Coordinates x y)) ≤ K := by
    intro x
    let φ := chartAt Coordinates x
    have hsm : IsSmoothMetricAt (chartMetric g x) (φ x) :=
      chartMetric_isSmoothMetricAt g x (φ.map_source (mem_chart_source Coordinates x))
    have hcd_nsq : ContDiffAt ℝ ∞ (fun z => curvatureNormSq (chartMetric g x) z) (φ x) := by
      unfold curvatureNormSq
      refine ContDiffAt.sum fun I _ => ContDiffAt.sum fun J _ => ?_
      have hprod : ∀ (s : Finset (Fin 4)), ContDiffAt ℝ ∞
          (fun z => ∏ k ∈ s, (chartMetric g x z)⁻¹ (I k) (J k)) (φ x) := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simpa using (contDiffAt_const (c := (1 : ℝ)))
        | @insert k s hks ih =>
          have : (fun z => ∏ j ∈ insert k s, (chartMetric g x z)⁻¹ (I j) (J j)) =
              fun z => (chartMetric g x z)⁻¹ (I k) (J k) * ∏ j ∈ s, (chartMetric g x z)⁻¹ (I j) (J j) := by
            ext z; exact Finset.prod_insert hks
          rw [this]; exact (contDiffAt_mat_inv hsm.1 hsm.det_pos.ne' (I k) (J k)).mul ih
      exact ((hprod Finset.univ).mul (contDiffAt_curvatureCovariant hsm I)).mul
        (contDiffAt_curvatureCovariant hsm J)
    let K : ℝ := Real.sqrt (curvatureNormSq (chartMetric g x) (φ x)) + 1
    have hK : 0 < K := by positivity
    have hcont : ContinuousAt (fun y => Real.sqrt (curvatureNormSq (chartMetric g x) (φ y))) x :=
      (Real.continuous_sqrt.continuousAt.comp hcd_nsq.continuousAt).comp
        (φ.continuousOn.continuousAt (φ.open_source.mem_nhds (mem_chart_source Coordinates x)))
    have hlt : Real.sqrt (curvatureNormSq (chartMetric g x) (φ x)) < K := by dsimp only [K]; linarith
    have hev : ∀ᶠ y in 𝓝 x, Real.sqrt (curvatureNormSq (chartMetric g x) (φ y)) < K :=
      hcont.eventually (gt_mem_nhds hlt)
    rcases mem_nhds_iff.mp (Filter.inter_mem hev (φ.open_source.mem_nhds (mem_chart_source Coordinates x))) with
      ⟨U, hUsub, hUopen, hxU⟩
    exact ⟨U, hUopen, hxU, fun y hy => (hUsub hy).2, K, hK, fun y hy => (hUsub hy).1.le⟩
  choose U hUopen hxU hUsrc K hKpos hKbd using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUopen (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  let c : ℝ := max 1 (t.sup' (by
    rcases (Set.univ_nonempty : (Set.univ : Set M).Nonempty) with ⟨x₀, hx₀⟩
    have := ht hx₀
    simp only [Set.mem_iUnion] at this
    rcases this with ⟨x, hxt, _⟩
    exact ⟨x, hxt⟩) K)
  have hc_pos : 0 < c := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨scaleSmoothMetric c hc_pos g, ?_⟩
  intro y
  have hy_cov := ht (Set.mem_univ y)
  simp only [Set.mem_iUnion] at hy_cov
  rcases hy_cov with ⟨x, hxt, hyU⟩
  have hKc : K x ≤ c := le_trans (Finset.le_sup' K hxt) (le_max_right _ _)
  have hy_src : y ∈ (chartAt Coordinates x).source := hUsrc x hyU
  have hsm_x : IsSmoothMetricAt (chartMetric g x) (chartAt Coordinates x y) :=
    chartMetric_isSmoothMetricAt g x ((chartAt Coordinates x).map_source hy_src)
  have hsec_x : ∀ v w : Coordinates,
      |∑ a : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        curvature (chartMetric (scaleSmoothMetric c hc_pos g) x) (chartAt Coordinates x y) a i j k *
          chartMetric (scaleSmoothMetric c hc_pos g) x (chartAt Coordinates x y) a l * v i * w j * w k * v l| ≤
      metricPairing (chartMetric (scaleSmoothMetric c hc_pos g) x (chartAt Coordinates x y)) v v *
        metricPairing (chartMetric (scaleSmoothMetric c hc_pos g) x (chartAt Coordinates x y)) w w -
      (metricPairing (chartMetric (scaleSmoothMetric c hc_pos g) x (chartAt Coordinates x y)) v w)^2 := by
    intro v w
    have hch : chartMetric (scaleSmoothMetric c hc_pos g) x = fun z => c • chartMetric g x z := by
      ext z i j; exact congrFun (congrFun (chartMetric_scale c hc_pos g x z) i) j
    rw [hch]
    have hcurv_eq : ∀ a i j k, curvature (fun z => c • chartMetric g x z) (chartAt Coordinates x y) a i j k =
        curvature (chartMetric g x) (chartAt Coordinates x y) a i j k := fun a i j k =>
      curvature_scale hc_pos hsm_x a i j k
    simp_rw [hcurv_eq, Matrix.smul_apply, smul_eq_mul]
    have hLHS_c : (∑ a : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        curvature (chartMetric g x) (chartAt Coordinates x y) a i j k *
          (c * chartMetric g x (chartAt Coordinates x y) a l) * v i * w j * w k * v l) =
        c * ∑ a : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          curvature (chartMetric g x) (chartAt Coordinates x y) a i j k *
            chartMetric g x (chartAt Coordinates x y) a l * v i * w j * w k * v l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    have hpair_c : ∀ u₁ u₂ : Coordinates,
        metricPairing (c • chartMetric g x (chartAt Coordinates x y)) u₁ u₂ =
        c * metricPairing (chartMetric g x (chartAt Coordinates x y)) u₁ u₂ := by
      intro u₁ u₂; unfold metricPairing
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring
    rw [hLHS_c, abs_mul, abs_of_pos hc_pos, hpair_c v v, hpair_c w w, hpair_c v w]
    have hbase := sec_bound_by_curvatureNormSq hsm_x v w
    have hle_c : Real.sqrt (curvatureNormSq (chartMetric g x) (chartAt Coordinates x y)) ≤ c :=
      (hKbd x y hyU).trans hKc
    have harea_nn : 0 ≤ metricPairing (chartMetric g x (chartAt Coordinates x y)) v v *
        metricPairing (chartMetric g x (chartAt Coordinates x y)) w w -
        (metricPairing (chartMetric g x (chartAt Coordinates x y)) v w)^2 := by
      have h1 := abs_nonneg (∑ a : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        curvature (chartMetric g x) (chartAt Coordinates x y) a i j k *
          chartMetric g x (chartAt Coordinates x y) a l * v i * w j * w k * v l)
      have hsq_nn : 0 ≤ Real.sqrt (curvatureNormSq (chartMetric g x) (chartAt Coordinates x y)) := Real.sqrt_nonneg _
      rcases eq_or_lt_of_le hsq_nn with h0 | hpos
      · -- Use Cauchy-Schwarz directly on `chartMetric g x (chartAt Coordinates x y)`!
        rcases posDef_exists_factor hsm_x.2.2 with ⟨N, _, hN⟩
        have hp : ∀ u₁ u₂ : Coordinates, metricPairing (chartMetric g x (chartAt Coordinates x y)) u₁ u₂ =
            ∑ i : Fin 4, (N.mulVec u₁) i * (N.mulVec u₂) i := by
          intro u₁ u₂; unfold metricPairing
          have hd : (∑ i : Fin 4, ∑ j : Fin 4, chartMetric g x (chartAt Coordinates x y) i j * u₁ i * u₂ j) =
              (fun i => u₁ i) ⬝ᵥ (chartMetric g x (chartAt Coordinates x y)).mulVec (fun j => u₂ j) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [hd, hN, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]; rfl
        rw [hp v v, hp w w, hp v w]
        have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (N.mulVec v) (N.mulVec w)
        simpa [sq] using sub_nonneg.mpr this
      · nlinarith
    have h1 := mul_le_mul_of_nonneg_left hbase hc_pos.le
    have h2 := mul_le_mul_of_nonneg_right hle_c harea_nn
    have h3 : c * (Real.sqrt (curvatureNormSq (chartMetric g x) (chartAt Coordinates x y)) *
        (metricPairing (chartMetric g x (chartAt Coordinates x y)) v v *
          metricPairing (chartMetric g x (chartAt Coordinates x y)) w w -
        metricPairing (chartMetric g x (chartAt Coordinates x y)) v w ^ 2)) ≤
        c * (c * (metricPairing (chartMetric g x (chartAt Coordinates x y)) v v *
          metricPairing (chartMetric g x (chartAt Coordinates x y)) w w -
        metricPairing (chartMetric g x (chartAt Coordinates x y)) v w ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 hc_pos.le
    linarith [h1.trans h3]
  obtain ⟨hτ, hJ, hrel⟩ := chartMetric_transition_pullback (scaleSmoothMetric c hc_pos g) x y hy_src
    (mem_chart_source Coordinates y)
  have hτy : (chartAt Coordinates x) ((chartAt Coordinates y).symm (chartAt Coordinates y y)) =
      chartAt Coordinates x y := by
    simp [(chartAt Coordinates y).left_inv (mem_chart_source Coordinates y)]
  have hsm_sc : IsSmoothMetricAt (chartMetric (scaleSmoothMetric c hc_pos g) x)
      ((chartAt Coordinates x) ((chartAt Coordinates y).symm (chartAt Coordinates y y))) := by
    rw [hτy]; exact chartMetric_isSmoothMetricAt (scaleSmoothMetric c hc_pos g) x ((chartAt Coordinates x).map_source hy_src)
  exact unitSectional_pullback hτ hJ hsm_sc hrel (by rw [hτy]; exact hsec_x)

/-- Determinant of `fderiv ℝ τ z` equals `Matrix.det (jacobianMat τ z)`. -/
private lemma fderiv_det_eq_jacobianMat_det (τ : Coordinates → Coordinates) (z : Coordinates) :
    (fderiv ℝ τ z).det = (jacobianMat τ z).det := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b (fderiv ℝ τ z).toLinearMap = jacobianMat τ z := by
    ext r c
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, b,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, jacobianMat, basisVec]
  rw [← hmat, LinearMap.det_toMatrix]

/-- `chartAt Coordinates q` maps measurable subsets of its source to measurable sets in `Coordinates`. -/
private lemma chartAt_image_measurable [MeasurableSpace M] [BorelSpace M] (q : M) {A : Set M} (hA : MeasurableSet A)
    (hAsub : A ⊆ (chartAt Coordinates q).source) :
    MeasurableSet ((chartAt Coordinates q) '' A) := by
  let φ := chartAt Coordinates q
  have heq : φ '' A = φ.target ∩ φ.symm ⁻¹' A := by
    ext z; constructor
    · rintro ⟨x, hxA, rfl⟩
      exact ⟨φ.map_source (hAsub hxA), by simpa [φ.left_inv (hAsub hxA)] using hxA⟩
    · rintro ⟨hz, hxA⟩
      exact ⟨φ.symm z, hxA, φ.right_inv hz⟩
  rw [heq]
  have hcont_sub : Continuous (fun z : φ.target => φ.symm z.1) :=
    continuousOn_iff_continuous_restrict.mp φ.continuousOn_invFun
  have hpre : MeasurableSet ((fun z : φ.target => φ.symm z.1) ⁻¹' A) :=
    hcont_sub.measurable hA
  have hemb : MeasurableEmbedding (Subtype.val : φ.target → Coordinates) :=
    MeasurableEmbedding.subtype_coe φ.open_target.measurableSet
  have him : (Subtype.val : φ.target → Coordinates) '' ((fun z : φ.target => φ.symm z.1) ⁻¹' A) =
      φ.target ∩ φ.symm ⁻¹' A := by
    ext z; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right, Set.mem_inter_iff]
    exact ⟨fun ⟨hz, h⟩ => ⟨hz, h⟩, fun ⟨hz, h⟩ => ⟨hz, h⟩⟩
  rw [← him]
  exact hemb.measurableSet_image.mpr hpre

/-- Each disjoint chart piece `chartPiece p i` is Borel measurable. -/
private lemma chartPiece_measurable [MeasurableSpace M] [BorelSpace M] {n : ℕ} (p : Fin n → M) (i : Fin n) :
    MeasurableSet (chartPiece p i) :=
  (chartAt Coordinates (p i)).open_source.measurableSet.diff
    (MeasurableSet.biUnion (Set.to_countable _) fun j _ => (chartAt Coordinates (p j)).open_source.measurableSet)

/-- Change-of-variables + partition-of-unity formula for `integrateMetric p g F`. -/
private lemma integrateMetric_eq_sum_partition {n : ℕ} (p : Fin n → M)
    (hcov : (⋃ i : Fin n, (chartAt Coordinates (p i)).source) = Set.univ)
    (ρ : SmoothPartitionOfUnity (Fin n) (𝓡 4) M Set.univ)
    (hρ : ρ.IsSubordinate fun i => (chartAt Coordinates (p i)).source)
    (g : SmoothMetric M) (F : MetricCoefficients → Coordinates → ℝ)
    (hF_cont : ∀ j : Fin n, ContinuousOn (fun z => F (chartMetric g (p j)) z)
      (chartAt Coordinates (p j)).target)
    (hF_inv : ∀ i j : Fin n, ∀ x ∈ (chartAt Coordinates (p i)).source ∩ (chartAt Coordinates (p j)).source,
      F (chartMetric g (p i)) (chartAt Coordinates (p i) x) =
      F (chartMetric g (p j)) (chartAt Coordinates (p j) x)) :
    integrateMetric p g F =
      ∑ j : Fin n, ∫ z in (chartAt Coordinates (p j)).target,
        ρ j ((chartAt Coordinates (p j)).symm z) * F (chartMetric g (p j)) z *
          Real.sqrt (chartMetric g (p j) z).det := by
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  have hpiece_meas : ∀ i : Fin n, MeasurableSet (chartPiece p i) := chartPiece_measurable p
  have hpiece_sub : ∀ i : Fin n, chartPiece p i ⊆ (chartAt Coordinates (p i)).source := fun i => Set.diff_subset
  have hpiece_disj : Pairwise fun i j => Disjoint (chartPiece p i) (chartPiece p j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (Set.mem_biUnion hlt hxi.1)
    · exact hxi.2 (Set.mem_biUnion hgt hxj.1)
  have hpiece_union : (⋃ i : Fin n, chartPiece p i) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ i : Fin n, (chartAt Coordinates (p i)).source := by rw [hcov]; trivial
    simp only [Set.mem_iUnion] at hx
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun i => x ∈ (chartAt Coordinates (p i)).source
    have hSne : S.Nonempty := by
      rcases hx with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i₀ := S.min' hSne
    have hi₀ : x ∈ (chartAt Coordinates (p i₀)).source := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    refine ⟨i₀, hi₀, ?_⟩
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists]
    intro j hj hxj
    have hle : i₀ ≤ j := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩)
    exact not_lt_of_ge hle hj
  have himage_meas : ∀ (j : Fin n) (A : Set M), MeasurableSet A → A ⊆ (chartAt Coordinates (p j)).source →
      MeasurableSet ((chartAt Coordinates (p j)) '' A) := fun j _ hA hAsub =>
    chartAt_image_measurable (p j) hA hAsub
  let hfun (j : Fin n) (z : Coordinates) : ℝ :=
    ρ j ((chartAt Coordinates (p j)).symm z) * F (chartMetric g (p j)) z *
      Real.sqrt (chartMetric g (p j) z).det
  have hfun_int : ∀ j : Fin n, IntegrableOn (hfun j) (chartAt Coordinates (p j)).target := by
    intro j
    let φ := chartAt Coordinates (p j)
    let K : Set Coordinates := φ '' tsupport (ρ j)
    have hK_sub : K ⊆ φ.target := by
      rintro z ⟨x, hx, rfl⟩
      exact φ.map_source (hρ j hx)
    have hK_comp : IsCompact K :=
      (isClosed_tsupport _).isCompact.image_of_continuousOn (φ.continuousOn.mono (hρ j))
    have hcont : ContinuousOn (hfun j) φ.target := by
      have h1 : ContinuousOn (fun z => ρ j (φ.symm z)) φ.target :=
        (ρ j).contMDiff.continuous.comp_continuousOn φ.continuousOn_invFun
      have h2 : ContinuousOn (fun z => Real.sqrt (chartMetric g (p j) z).det) φ.target := by
        intro z hz
        have hsm := chartMetric_isSmoothMetricAt g (p j) hz
        exact (Real.continuous_sqrt.continuousAt.comp (contDiffAt_mat_det hsm.1).continuousAt).continuousWithinAt
      exact (h1.mul (hF_cont j)).mul h2
    have hzero : ∀ z ∈ φ.target \ K, hfun j z = 0 := by
      intro z ⟨hz, hzK⟩
      have hnot : φ.symm z ∉ tsupport (ρ j) := fun hm => hzK ⟨φ.symm z, hm, φ.right_inv hz⟩
      have h0 : ρ j (φ.symm z) = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [hfun, φ, h0]
    have hK_int : IntegrableOn (hfun j) K := (hcont.mono hK_sub).integrableOn_compact hK_comp
    have hdiff_int : IntegrableOn (hfun j) (φ.target \ K) :=
      (MeasureTheory.integrableOn_zero (s := φ.target \ K)).congr_fun
        (fun z hz => (hzero z hz).symm) (φ.open_target.measurableSet.diff hK_comp.measurableSet)
    rw [← Set.union_diff_cancel hK_sub]
    exact hK_int.union hdiff_int
  -- For each pair `(i, j)`, change of variables relates `hfun j` on `φ_j '' (chartPiece p i ∩ φ_j.source)`
  -- to `ρ j (φ_i.symm z) * F (G_i) z * √(det G_i z)` on `φ_i '' chartPiece p i` (both integral and integrability).
  have hcov_pair_both : ∀ i j : Fin n,
      ((∫ z in (chartAt Coordinates (p j)) '' (chartPiece p i ∩ (chartAt Coordinates (p j)).source), hfun j z) =
        ∫ z in (chartAt Coordinates (p i)) '' chartPiece p i,
          ρ j ((chartAt Coordinates (p i)).symm z) * F (chartMetric g (p i)) z *
            Real.sqrt (chartMetric g (p i) z).det) ∧
      IntegrableOn (fun z => ρ j ((chartAt Coordinates (p i)).symm z) * F (chartMetric g (p i)) z *
        Real.sqrt (chartMetric g (p i) z).det) ((chartAt Coordinates (p i)) '' chartPiece p i) := by
    intro i j
    let φ₁ := chartAt Coordinates (p j)
    let φ₂ := chartAt Coordinates (p i)
    let τ : Coordinates → Coordinates := fun y => φ₁ (φ₂.symm y)
    let s : Set Coordinates := φ₂ '' (chartPiece p i ∩ φ₁.source)
    have hs_meas : MeasurableSet s :=
      himage_meas i (chartPiece p i ∩ φ₁.source) ((hpiece_meas i).inter φ₁.open_source.measurableSet)
        (Set.inter_subset_left.trans (hpiece_sub i))
    have hτ_img : τ '' s = φ₁ '' (chartPiece p i ∩ φ₁.source) := by
      ext z; simp only [Set.mem_image, s, τ]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by simp [φ₂.left_inv (hpiece_sub i hx.1)]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨φ₂ x, ⟨x, hx, rfl⟩, by simp [φ₂.left_inv (hpiece_sub i hx.1)]⟩
    have hτ_inj : Set.InjOn τ s := by
      rintro y₁ ⟨x₁, hx₁, rfl⟩ y₂ ⟨x₂, hx₂, rfl⟩ hEq
      simp only [τ, φ₂.left_inv (hpiece_sub i hx₁.1), φ₂.left_inv (hpiece_sub i hx₂.1)] at hEq
      have hx : x₁ = x₂ := φ₁.injOn hx₁.2 hx₂.2 hEq
      rw [hx]
    have hτ_fd : ∀ y ∈ s, HasFDerivWithinAt τ (fderiv ℝ τ y) s y := by
      rintro y ⟨x, hx, rfl⟩
      obtain ⟨hτcd, _, _⟩ := chartMetric_transition_pullback g (p j) (p i) hx.2 (hpiece_sub i hx.1)
      exact (hτcd.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hpt : ∀ y ∈ s, |(fderiv ℝ τ y).det| • hfun j (τ y) =
        ρ j (φ₂.symm y) * F (chartMetric g (p i)) y * Real.sqrt (chartMetric g (p i) y).det := by
      rintro y ⟨x, hx, rfl⟩
      obtain ⟨hτcd, hJ, hrel⟩ := chartMetric_transition_pullback g (p j) (p i) hx.2 (hpiece_sub i hx.1)
      have hτx : τ (φ₂ x) = φ₁ x := by simp [τ, φ₂.left_inv (hpiece_sub i hx.1)]
      have hdet_eq : (chartMetric g (p i) (φ₂ x)).det =
          (jacobianMat τ (φ₂ x)).det ^ 2 * (chartMetric g (p j) (φ₁ x)).det := by
        have hr0 := hrel.self_of_nhds
        change chartMetric g (p i) (φ₂ x) = (jacobianMat τ (φ₂ x))ᵀ * chartMetric g (p j) (τ (φ₂ x)) * jacobianMat τ (φ₂ x) at hr0
        rw [hr0, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hτx]; ring
      have hsq_eq : Real.sqrt (chartMetric g (p i) (φ₂ x)).det =
          |(jacobianMat τ (φ₂ x)).det| * Real.sqrt (chartMetric g (p j) (φ₁ x)).det := by
        rw [hdet_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      have hFi : F (chartMetric g (p i)) (φ₂ x) = F (chartMetric g (p j)) (φ₁ x) :=
        hF_inv i j x ⟨hpiece_sub i hx.1, hx.2⟩
      simp only [smul_eq_mul, hfun, φ₁, φ₂, fderiv_det_eq_jacobianMat_det, hτx,
        (chartAt Coordinates (p j)).left_inv hx.2, (chartAt Coordinates (p i)).left_inv (hpiece_sub i hx.1),
        hsq_eq, hFi]
      ring
    have hs_sub : s ⊆ φ₂ '' chartPiece p i := Set.image_mono Set.inter_subset_left
    have hzero_diff : ∀ y ∈ (φ₂ '' chartPiece p i) \ s,
        ρ j (φ₂.symm y) * F (chartMetric g (p i)) y * Real.sqrt (chartMetric g (p i) y).det = 0 := by
      intro y hy
      rcases hy.1 with ⟨x, hxi, rfl⟩
      have hx_not : x ∉ φ₁.source := fun hx1 => hy.2 ⟨x, ⟨hxi, hx1⟩, rfl⟩
      have hx_notsupp : x ∉ tsupport (ρ j) := fun hm => hx_not (hρ j hm)
      have h0 : ρ j x = 0 := image_eq_zero_of_notMem_tsupport hx_notsupp
      simp [φ₂.left_inv (hpiece_sub i hxi), h0]
    constructor
    · rw [← hτ_img, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hs_meas hτ_fd hτ_inj (hfun j)]
      rw [MeasureTheory.setIntegral_congr_fun hs_meas hpt]
      exact (MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (himage_meas i (chartPiece p i) (hpiece_meas i) (hpiece_sub i)) hs_sub hzero_diff).symm
    · have himg_int : IntegrableOn (hfun j) (τ '' s) := by
        rw [hτ_img]
        exact (hfun_int j).mono_set (by rintro z ⟨x, hx, rfl⟩; exact φ₁.map_source hx.2)
      have hs_int0 : IntegrableOn (fun y => |(fderiv ℝ τ y).det| • hfun j (τ y)) s :=
        (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs_meas hτ_fd hτ_inj (hfun j)).mp himg_int
      have hs_int : IntegrableOn (fun y => ρ j (φ₂.symm y) * F (chartMetric g (p i)) y *
          Real.sqrt (chartMetric g (p i) y).det) s := hs_int0.congr_fun hpt hs_meas
      have hdiff_meas : MeasurableSet ((φ₂ '' chartPiece p i) \ s) :=
        (himage_meas i (chartPiece p i) (hpiece_meas i) (hpiece_sub i)).diff hs_meas
      have hdiff_int : IntegrableOn (fun y => ρ j (φ₂.symm y) * F (chartMetric g (p i)) y *
          Real.sqrt (chartMetric g (p i) y).det) ((φ₂ '' chartPiece p i) \ s) :=
        (MeasureTheory.integrableOn_zero (s := (φ₂ '' chartPiece p i) \ s)).congr_fun
          (fun y hy => (hzero_diff y hy).symm) hdiff_meas
      rw [← Set.union_diff_cancel hs_sub]
      exact hs_int.union hdiff_int
  have hcov_pair : ∀ i j : Fin n,
      (∫ z in (chartAt Coordinates (p j)) '' (chartPiece p i ∩ (chartAt Coordinates (p j)).source), hfun j z) =
      ∫ z in (chartAt Coordinates (p i)) '' chartPiece p i,
        ρ j ((chartAt Coordinates (p i)).symm z) * F (chartMetric g (p i)) z *
          Real.sqrt (chartMetric g (p i) z).det := fun i j => (hcov_pair_both i j).1
  have hterm_int : ∀ i j : Fin n,
      IntegrableOn (fun z => ρ j ((chartAt Coordinates (p i)).symm z) * F (chartMetric g (p i)) z *
        Real.sqrt (chartMetric g (p i) z).det) ((chartAt Coordinates (p i)) '' chartPiece p i) :=
    fun i j => (hcov_pair_both i j).2
  -- Now sum over `j` on RHS using `setIntegral_biUnion_finset`, swap `∑ j, ∑ i` → `∑ i, ∑ j`, and sum `ρ j` to `1`!
  have hRHS_split : ∀ j : Fin n,
      (∫ z in (chartAt Coordinates (p j)).target, hfun j z) =
      ∑ i : Fin n, ∫ z in (chartAt Coordinates (p j)) '' (chartPiece p i ∩ (chartAt Coordinates (p j)).source), hfun j z := by
    intro j
    let φ := chartAt Coordinates (p j)
    have hunion : φ.target = ⋃ i ∈ (Finset.univ : Finset (Fin n)), φ '' (chartPiece p i ∩ φ.source) := by
      ext z; simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_image, Set.mem_inter_iff]
      constructor
      · intro hz
        have hx : φ.symm z ∈ ⋃ i : Fin n, chartPiece p i := by rw [hpiece_union]; trivial
        rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        exact ⟨i, φ.symm z, ⟨hi, φ.map_target hz⟩, φ.right_inv hz⟩
      · rintro ⟨i, x, ⟨_, hx⟩, rfl⟩; exact φ.map_source hx
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n))
        (fun i => φ '' (chartPiece p i ∩ φ.source)) := by
      intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
      have hx : x₁ = x₂ := φ.injOn hx₁.2 hx₂.2 hEq.symm
      subst hx
      exact Set.disjoint_left.mp (hpiece_disj hne) hx₁.1 hx₂.1
    conv_lhs => rw [hunion]
    exact MeasureTheory.integral_biUnion_finset Finset.univ
      (fun i _ => himage_meas j (chartPiece p i ∩ φ.source)
        ((hpiece_meas i).inter φ.open_source.measurableSet) Set.inter_subset_right)
      hdisj (fun i _ => (hfun_int j).mono_set (by
        rintro z ⟨x, hx, rfl⟩; exact φ.map_source hx.2))
  -- Assemble!
  change ∑ i : Fin n, ∫ z in (chartAt Coordinates (p i)) '' chartPiece p i,
      F (chartMetric g (p i)) z * Real.sqrt (chartMetric g (p i) z).det =
    ∑ j : Fin n, ∫ z in (chartAt Coordinates (p j)).target, hfun j z
  simp_rw [hRHS_split, hcov_pair]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← MeasureTheory.integral_finset_sum _ (fun j _ => hterm_int i j)]
  refine MeasureTheory.setIntegral_congr_fun
    (himage_meas i (chartPiece p i) (hpiece_meas i) (hpiece_sub i)) fun z hz => ?_
  rcases hz with ⟨x, hxi, rfl⟩
  have hsum1 : ∑ j : Fin n, ρ j x = 1 := by
    simpa [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ x)
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  simp only [(chartAt Coordinates (p i)).left_inv (hpiece_sub i hxi), hsum1, one_mul]

-- Part D3: Gauss-Bonnet Metric Invariance (`integrateMetric_gaussBonnet_eq`) and final `OMA.solution`.

private lemma gaussBonnetDensity_continuousOn_chart (g : SmoothMetric M) (q : M) :
    ContinuousOn (fun z => gaussBonnetDensity (chartMetric g q) z) (chartAt Coordinates q).target := by
  intro z hz
  have hsm := chartMetric_isSmoothMetricAt g q hz
  have heq : (fun y => gaussBonnetDensity (chartMetric g q) y) =ᶠ[𝓝 z]
      fun y => pfaffianSum (fun a b c d => curvatureCovariant (chartMetric g q) y (vec4 a b c d)) /
        (4 * (chartMetric g q y).det) := by
    filter_upwards [hsm.eventually] with y hy
    rw [pfaffianSum_eq_gaussBonnet hy]
    have hdp : (chartMetric g q y).det ≠ 0 := hy.det_pos.ne'
    field_simp [hdp]
  have hcd_pf : ContDiffAt ℝ ∞ (fun y => pfaffianSum (fun a b c d =>
      curvatureCovariant (chartMetric g q) y (vec4 a b c d))) z := by
    unfold pfaffianSum
    refine ContDiffAt.sum fun σ _ => ContDiffAt.sum fun τ _ => ?_
    exact ((contDiffAt_const.mul contDiffAt_const).mul (contDiffAt_curvatureCovariant hsm _)).mul
      (contDiffAt_curvatureCovariant hsm _)
  have hcd_den : ContDiffAt ℝ ∞ (fun y => 4 * (chartMetric g q y).det) z :=
    contDiffAt_const.mul (contDiffAt_mat_det hsm.1)
  have hcont := (hcd_pf.div hcd_den (mul_ne_zero (by norm_num) hsm.det_pos.ne')).continuousAt
  exact (hcont.congr heq.symm).continuousWithinAt

private lemma gaussBonnetDensity_chart_invariant (g : SmoothMetric M) (q₁ q₂ : M) {x : M}
    (hx₁ : x ∈ (chartAt Coordinates q₁).source) (hx₂ : x ∈ (chartAt Coordinates q₂).source) :
    gaussBonnetDensity (chartMetric g q₁) (chartAt Coordinates q₁ x) =
      gaussBonnetDensity (chartMetric g q₂) (chartAt Coordinates q₂ x) := by
  obtain ⟨hτ, hJ, hrel⟩ := chartMetric_transition_pullback g q₂ q₁ hx₂ hx₁
  have hτx : (chartAt Coordinates q₂) ((chartAt Coordinates q₁).symm (chartAt Coordinates q₁ x)) =
      chartAt Coordinates q₂ x := by simp [(chartAt Coordinates q₁).left_inv hx₁]
  have hsm := chartMetric_isSmoothMetricAt g q₂ ((chartAt Coordinates q₂).map_source hx₂)
  simpa [hτx] using gaussBonnetDensity_pullback hτ hJ (by rw [hτx]; exact hsm) hrel

/-- Smooth 1-parameter invariance of the 4D Gauss-Bonnet integral across any two smooth metrics. -/
private lemma integrateMetric_gaussBonnet_eq {n : ℕ} (p : Fin n → M)
    (hcov : (⋃ i : Fin n, (chartAt Coordinates (p i)).source) = Set.univ)
    (g₀ g₁ : SmoothMetric M) :
    integrateMetric p g₀ gaussBonnetDensity = integrateMetric p g₁ gaussBonnetDensity := by
  classical
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡 4) isClosed_univ
    (fun i : Fin n => (chartAt Coordinates (p i)).source)
    (fun i => (chartAt Coordinates (p i)).open_source)
    (by rw [hcov])
  let gPath : ℝ → SmoothMetric M := fun t => convexSmoothMetric g₀ g₁ t
  let GPath (j : Fin n) : ℝ → MetricCoefficients := fun t => chartMetric (gPath t) (p j)
  have hα_cd : ContDiff ℝ ∞ interpAlpha := by
    unfold interpAlpha
    exact (contDiff_const.sub Real.contDiff_cos).div_const 2
  have hG_cd_at : ∀ (j : Fin n) (t : ℝ) {z : Coordinates}, z ∈ (chartAt Coordinates (p j)).target →
      ∀ a b : Fin 4, ContDiffAt ℝ ∞ (fun q : ℝ × Coordinates => GPath j q.1 q.2 a b) (t, z) := by
    intro j t z hz a b
    have h0 := chartMetric_isSmoothMetricAt g₀ (p j) hz
    have h1 := chartMetric_isSmoothMetricAt g₁ (p j) hz
    have heq : (fun q : ℝ × Coordinates => GPath j q.1 q.2 a b) =
        fun q => (1 - interpAlpha q.1) * chartMetric g₀ (p j) q.2 a b +
          interpAlpha q.1 * chartMetric g₁ (p j) q.2 a b := by
      ext ⟨s, y⟩; simp [GPath, gPath, chartMetric_convex]
    rw [heq]
    exact ((contDiffAt_const.sub (hα_cd.contDiffAt.comp (t, z) contDiffAt_fst)).mul
        ((h0.1 a b).comp (t, z) contDiffAt_snd)).add
      ((hα_cd.contDiffAt.comp (t, z) contDiffAt_fst).mul
        ((h1.1 a b).comp (t, z) contDiffAt_snd))
  have hGfam : ∀ (j : Fin n) (t : ℝ) {z : Coordinates}, z ∈ (chartAt Coordinates (p j)).target →
      IsSmoothMetricFamilyAt (GPath j) t z := by
    intro j t z hz
    refine ⟨hG_cd_at j t hz, ?_, (chartMetric_isSmoothMetricAt (gPath t) (p j) hz).2.2⟩
    filter_upwards [continuousAt_snd.eventually ((chartAt Coordinates (p j)).open_target.mem_nhds hz)] with q hq
    exact ⟨by ext a b; exact (gPath q.1).symm _ _ _, hG_cd_at j q.1 hq⟩
  have hρ_cd : ∀ (j k : Fin n) {z : Coordinates}, z ∈ (chartAt Coordinates (p k)).target →
      ContDiffAt ℝ ∞ (fun y => ρ j ((chartAt Coordinates (p k)).symm y)) z := by
    intro j k z hz
    let φ := chartAt Coordinates (p k)
    have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ φ.symm z :=
      (contMDiffOn_chart_symm (I := 𝓡 4) (H := Coordinates) (x := p k) z hz).contMDiffAt (φ.open_target.mem_nhds hz)
    exact contMDiffAt_iff_contDiffAt.mp (((ρ j).contMDiff.contMDiffAt).comp z h1)
  -- Global integral as a function of `t : ℝ`:
  let I : ℝ → ℝ := fun t => integrateMetric p (gPath t) gaussBonnetDensity
  let Fext (j : Fin n) (t : ℝ) (z : Coordinates) : ℝ :=
    if z ∈ (chartAt Coordinates (p j)).target then
      ρ j ((chartAt Coordinates (p j)).symm z) * pfaffianDensity (GPath j t) z
    else 0
  let Vext (j : Fin n) (t : ℝ) (i : Fin 4) (z : Coordinates) : ℝ :=
    if z ∈ (chartAt Coordinates (p j)).target then
      ρ j ((chartAt Coordinates (p j)).symm z) * Real.sqrt (GPath j t z).det *
        transgressionField (GPath j) t z i
    else 0
  let dρW (j : Fin n) (t : ℝ) (z : Coordinates) : ℝ :=
    if z ∈ (chartAt Coordinates (p j)).target then
      (∑ i : Fin 4, coordinateDerivative i (fun y => ρ j ((chartAt Coordinates (p j)).symm y)) z *
        transgressionField (GPath j) t z i) * Real.sqrt (GPath j t z).det
    else 0
  let Fext' (j : Fin n) (t : ℝ) (z : Coordinates) : ℝ :=
    if z ∈ (chartAt Coordinates (p j)).target then
      ρ j ((chartAt Coordinates (p j)).symm z) *
        ∑ i : Fin 4, coordinateDerivative i
          (fun y => Real.sqrt (GPath j t y).det * transgressionField (GPath j) t y i) z
    else 0
  have hI_eq : ∀ t : ℝ, I t = ∑ j : Fin n, ∫ z : Coordinates, Fext j t z := by
    intro t
    rw [show I t = _ from integrateMetric_eq_sum_partition p hcov ρ hρ (gPath t) gaussBonnetDensity
      (fun j => gaussBonnetDensity_continuousOn_chart (gPath t) (p j))
      (fun i j x hx => gaussBonnetDensity_chart_invariant (gPath t) (p i) (p j) hx.1 hx.2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    let φ := chartAt Coordinates (p j)
    symm
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := φ.target) (fun z hz => by simp [Fext, φ, hz])]
    refine MeasureTheory.setIntegral_congr_fun φ.open_target.measurableSet fun z hz => ?_
    have hsm := chartMetric_isSmoothMetricAt (gPath t) (p j) hz
    simp only [Fext, GPath, φ, hz, ↓reduceIte, pfaffianDensity_eq_gaussBonnet_mul_sqrt hsm]
    ring
  -- Prove `HasDerivAt I 0 t₀` for every `t₀ : ℝ`!
  have hI_deriv : ∀ t₀ : ℝ, HasDerivAt I 0 t₀ := by
    intro t₀
    -- Step A: Differentiate under the integral sign on each chart `j`!
    have hj_deriv : ∀ j : Fin n, HasDerivAt (fun t => ∫ z : Coordinates, Fext j t z)
        (∫ z : Coordinates, Fext' j t₀ z) t₀ := by
      intro j
      let φ := chartAt Coordinates (p j)
      let K : Set Coordinates := φ '' tsupport (ρ j)
      have hK_sub : K ⊆ φ.target := by rintro z ⟨x, hx, rfl⟩; exact φ.map_source (hρ j hx)
      have hK_comp : IsCompact K :=
        (isClosed_tsupport _).isCompact.image_of_continuousOn (φ.continuousOn.mono (hρ j))
      have hF_zero : ∀ t : ℝ, ∀ z : Coordinates, z ∉ K → Fext j t z = 0 := by
        intro t z hzK
        by_cases hz : z ∈ φ.target
        · have hnot : φ.symm z ∉ tsupport (ρ j) := fun hm => hzK ⟨φ.symm z, hm, φ.right_inv hz⟩
          simp [Fext, φ, hz, image_eq_zero_of_notMem_tsupport hnot]
        · simp [Fext, φ, hz]
      have hF'_zero : ∀ t : ℝ, ∀ z : Coordinates, z ∉ K → Fext' j t z = 0 := by
        intro t z hzK
        by_cases hz : z ∈ φ.target
        · have hnot : φ.symm z ∉ tsupport (ρ j) := fun hm => hzK ⟨φ.symm z, hm, φ.right_inv hz⟩
          simp [Fext', φ, hz, image_eq_zero_of_notMem_tsupport hnot]
        · simp [Fext', φ, hz]
      have hF_cont : ∀ t : ℝ, Continuous (Fext j t) := by
        intro t
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hzK : z ∈ K
        · have hz := hK_sub hzK
          have hsm := chartMetric_isSmoothMetricAt (gPath t) (p j) hz
          have hev : Fext j t =ᶠ[𝓝 z] fun y => ρ j (φ.symm y) * pfaffianDensity (GPath j t) y := by
            filter_upwards [φ.open_target.mem_nhds hz] with y hy; simp [Fext, φ, hy]
          have hcd_pf : ContDiffAt ℝ ∞ (fun y => pfaffianDensity (GPath j t) y) z := by
            unfold pfaffianDensity
            have h1 : ContDiffAt ℝ ∞ (fun y => pfaffianSum (fun a b c d =>
                curvatureCovariant (GPath j t) y (vec4 a b c d))) z := by
              unfold pfaffianSum
              refine ContDiffAt.sum fun σ _ => ContDiffAt.sum fun τ _ => ?_
              exact ((contDiffAt_const.mul contDiffAt_const).mul (contDiffAt_curvatureCovariant hsm _)).mul
                (contDiffAt_curvatureCovariant hsm _)
            have h2 : ContDiffAt ℝ ∞ (fun y => 4 * Real.sqrt (GPath j t y).det) z :=
              contDiffAt_const.mul ((contDiffAt_mat_det hsm.1).sqrt hsm.det_pos.ne')
            exact h1.div h2 (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hsm.det_pos).ne')
          exact ((hρ_cd j j hz).mul hcd_pf).continuousAt.congr hev.symm
        · have hev : Fext j t =ᶠ[𝓝 z] fun _ => 0 := by
            filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hzK] with y hy
            exact hF_zero t y hy
          exact continuousAt_const.congr hev.symm
      have hF'_cont_prod : Continuous (fun q : ℝ × Coordinates => Fext' j q.1 q.2) := by
        rw [continuous_iff_continuousAt]
        intro ⟨t, z⟩
        by_cases hzK : z ∈ K
        · have hz := hK_sub hzK
          have hfam := hGfam j t hz
          have hev : (fun q : ℝ × Coordinates => Fext' j q.1 q.2) =ᶠ[𝓝 (t, z)]
              fun q => ρ j (φ.symm q.2) * ∑ i : Fin 4, coordinateDerivative i
                (fun y => Real.sqrt (GPath j q.1 y).det * transgressionField (GPath j) q.1 y i) q.2 := by
            filter_upwards [continuousAt_snd.eventually (φ.open_target.mem_nhds hz)] with q hq
            have hq' : q.2 ∈ φ.target := hq
            simp [Fext', φ, hq']
          have hcd : ContDiffAt ℝ ∞ (fun q : ℝ × Coordinates => ρ j (φ.symm q.2) *
              ∑ i : Fin 4, coordinateDerivative i
                (fun y => Real.sqrt (GPath j q.1 y).det * transgressionField (GPath j) q.1 y i) q.2) (t, z) := by
            refine ((hρ_cd j j hz).comp (t, z) contDiffAt_snd).mul (ContDiffAt.sum fun i _ => ?_)
            exact contDiffAt_coordDeriv_z
              (f := fun q : ℝ × Coordinates => Real.sqrt (GPath j q.1 q.2).det * transgressionField (GPath j) q.1 q.2 i)
              (((contDiffAt_mat_det hfam.1).sqrt hfam.at_t.det_pos.ne').mul (contDiffAt_transgressionField hfam i)) i
          exact hcd.continuousAt.congr hev.symm
        · have hev : (fun q : ℝ × Coordinates => Fext' j q.1 q.2) =ᶠ[𝓝 (t, z)] fun _ => 0 := by
            filter_upwards [continuousAt_snd.eventually (hK_comp.isClosed.isOpen_compl.mem_nhds hzK)] with q hq
            exact hF'_zero q.1 q.2 hq
          exact continuousAt_const.congr hev.symm
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK_comp).exists_bound_of_continuousOn (s := Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ K)
        hF'_cont_prod.continuousOn
      let bound : Coordinates → ℝ := K.indicator (fun _ => max B 0)
      have hbound_int : Integrable bound volume :=
        (integrableOn_const (hs := hK_comp.measure_lt_top.ne)).integrable_indicator hK_comp.measurableSet
      have hF_int : Integrable (Fext j t₀) volume := by
        have hcs : HasCompactSupport (Fext j t₀) :=
          HasCompactSupport.of_support_subset_isCompact hK_comp (fun z hz => by
            by_contra hnot; exact hz (hF_zero t₀ z hnot))
        exact (hF_cont t₀).integrable_of_hasCompactSupport hcs
      have h_le : ∀ᵐ z ∂volume, ∀ t ∈ Set.Ioo (t₀ - 1) (t₀ + 1), ‖Fext' j t z‖ ≤ bound z := by
        refine Filter.Eventually.of_forall fun z t ht => ?_
        by_cases hzK : z ∈ K
        · simp only [bound, Set.indicator_of_mem hzK]
          exact (hB (t, z) ⟨⟨ht.1.le, ht.2.le⟩, hzK⟩).trans (le_max_left _ _)
        · simp only [bound, Set.indicator_of_notMem hzK, hF'_zero t z hzK, norm_zero, le_rfl]
      have h_diff : ∀ᵐ z ∂volume, ∀ t ∈ Set.Ioo (t₀ - 1) (t₀ + 1),
          HasDerivAt (fun s => Fext j s z) (Fext' j t z) t := by
        refine Filter.Eventually.of_forall fun z t _ => ?_
        by_cases hz : z ∈ φ.target
        · simp only [Fext, Fext', φ, hz, ↓reduceIte]
          exact (transgression_variational_identity (hGfam j t hz)).const_mul _
        · simp only [Fext, Fext', φ, hz, ↓reduceIte]
          exact hasDerivAt_const t (0 : ℝ)
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds (by linarith) (by linarith))
        (Filter.Eventually.of_forall fun t => (hF_cont t).aestronglyMeasurable) hF_int
        (hF'_cont_prod.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        h_le hbound_int h_diff).2
    -- Step B: Integration by parts on each chart `j` reduces `∫ Fext' j t₀` to `- ∫ dρW j t₀`!
    have hj_ibp : ∀ j : Fin n, (∫ z : Coordinates, Fext' j t₀ z) = -(∫ z : Coordinates, dρW j t₀ z) := by
      intro j
      let φ := chartAt Coordinates (p j)
      let K : Set Coordinates := φ '' tsupport (ρ j)
      have hK_sub : K ⊆ φ.target := by rintro z ⟨x, hx, rfl⟩; exact φ.map_source (hρ j hx)
      have hK_comp : IsCompact K :=
        (isClosed_tsupport _).isCompact.image_of_continuousOn (φ.continuousOn.mono (hρ j))
      have hV_cd : ∀ i : Fin 4, ContDiff ℝ 1 (Vext j t₀ i) := by
        intro i
        rw [contDiff_iff_contDiffAt]
        intro z
        by_cases hzK : z ∈ K
        · have hz := hK_sub hzK
          have hfam := hGfam j t₀ hz
          have hev : Vext j t₀ i =ᶠ[𝓝 z] fun y => ρ j (φ.symm y) * Real.sqrt (GPath j t₀ y).det *
              transgressionField (GPath j) t₀ y i := by
            filter_upwards [φ.open_target.mem_nhds hz] with y hy; simp [Vext, φ, hy]
          have hcd_inf : ContDiffAt ℝ ∞ (fun y => ρ j (φ.symm y) * Real.sqrt (GPath j t₀ y).det *
              transgressionField (GPath j) t₀ y i) z :=
            ((hρ_cd j j hz).mul ((contDiffAt_mat_det hfam.at_t.1).sqrt hfam.at_t.det_pos.ne')).mul
              ((contDiffAt_transgressionField hfam i).comp z (contDiffAt_const.prodMk contDiffAt_id))
          exact (hcd_inf.of_le (by exact WithTop.coe_le_coe.mpr le_top)).congr_of_eventuallyEq hev
        · have hev : Vext j t₀ i =ᶠ[𝓝 z] fun _ => 0 := by
            filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hzK] with y hy
            by_cases hyt : y ∈ φ.target
            · have hnot : φ.symm y ∉ tsupport (ρ j) := fun hm => hy ⟨φ.symm y, hm, φ.right_inv hyt⟩
              simp [Vext, φ, hyt, image_eq_zero_of_notMem_tsupport hnot]
            · simp [Vext, φ, hyt]
          exact contDiffAt_const.congr_of_eventuallyEq hev
      have hV_cs : ∀ i : Fin 4, HasCompactSupport (Vext j t₀ i) := fun i =>
        HasCompactSupport.of_support_subset_isCompact hK_comp (fun z hz => by
          by_contra hnot; apply hz
          by_cases hyt : z ∈ φ.target
          · have hnot' : φ.symm z ∉ tsupport (ρ j) := fun hm => hnot ⟨φ.symm z, hm, φ.right_inv hyt⟩
            simp [Vext, φ, hyt, image_eq_zero_of_notMem_tsupport hnot']
          · simp [Vext, φ, hyt])
      have hdiv0 := divergence_integral_zero (fun i => Vext j t₀ i) hV_cd hV_cs
      have hpt : ∀ z : Coordinates, (∑ i : Fin 4, coordinateDerivative i (Vext j t₀ i) z) =
          Fext' j t₀ z + dρW j t₀ z := by
        intro z
        by_cases hz : z ∈ φ.target
        · have hfam := hGfam j t₀ hz
          have hρ_diff : DifferentiableAt ℝ (fun y => ρ j (φ.symm y)) z :=
            (hρ_cd j j hz).differentiableAt (by simp)
          have hV_eq : ∀ i : Fin 4, Vext j t₀ i =ᶠ[𝓝 z] fun y =>
              ρ j (φ.symm y) * (Real.sqrt (GPath j t₀ y).det * transgressionField (GPath j) t₀ y i) := by
            intro i; filter_upwards [φ.open_target.mem_nhds hz] with y hy; simp [Vext, φ, hy, mul_assoc]
          have hW_diff : ∀ i : Fin 4, DifferentiableAt ℝ (fun y =>
              Real.sqrt (GPath j t₀ y).det * transgressionField (GPath j) t₀ y i) z := fun i =>
            (((contDiffAt_mat_det hfam.at_t.1).sqrt hfam.at_t.det_pos.ne').differentiableAt (by simp)).fun_mul
              (((contDiffAt_transgressionField hfam i).comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
          have hsum_eq : (∑ i : Fin 4, coordinateDerivative i (Vext j t₀ i) z) =
              ∑ i : Fin 4, (ρ j (φ.symm z) * coordinateDerivative i
                  (fun y => Real.sqrt (GPath j t₀ y).det * transgressionField (GPath j) t₀ y i) z +
                coordinateDerivative i (fun y => ρ j (φ.symm y)) z *
                  transgressionField (GPath j) t₀ z i * Real.sqrt (GPath j t₀ z).det) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [coordDeriv_congr (hV_eq i), coordDeriv_mul hρ_diff (hW_diff i)]; ring
          rw [hsum_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          simp [Fext', dρW, φ, hz]
        · have hnotK : z ∉ K := fun hm => hz (hK_sub hm)
          have h0_l : ∑ i : Fin 4, coordinateDerivative i (Vext j t₀ i) z = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hev : Vext j t₀ i =ᶠ[𝓝 z] fun _ => 0 := by
              filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hnotK] with y hy
              by_cases hyt : y ∈ φ.target
              · have hnot' : φ.symm y ∉ tsupport (ρ j) := fun hm => hy ⟨φ.symm y, hm, φ.right_inv hyt⟩
                simp [Vext, φ, hyt, image_eq_zero_of_notMem_tsupport hnot']
              · simp [Vext, φ, hyt]
            rw [coordDeriv_congr hev, coordDeriv_const]
          rw [h0_l]; simp [Fext', dρW, φ, hz]
      have hF'_int : Integrable (Fext' j t₀) volume := by
        have hcont : Continuous (Fext' j t₀) := by
          rw [continuous_iff_continuousAt]; intro z
          by_cases hzK : z ∈ K
          · have hz := hK_sub hzK; have hfam := hGfam j t₀ hz
            have hev : Fext' j t₀ =ᶠ[𝓝 z] fun y => ρ j (φ.symm y) * ∑ i : Fin 4, coordinateDerivative i
                (fun w => Real.sqrt (GPath j t₀ w).det * transgressionField (GPath j) t₀ w i) y := by
              filter_upwards [φ.open_target.mem_nhds hz] with y hy; simp [Fext', φ, hy]
            have hcd : ContDiffAt ℝ ∞ (fun y => ρ j (φ.symm y) * ∑ i : Fin 4, coordinateDerivative i
                (fun w => Real.sqrt (GPath j t₀ w).det * transgressionField (GPath j) t₀ w i) y) z :=
              (hρ_cd j j hz).mul (ContDiffAt.sum fun i _ => contDiffAt_coordDeriv_infty
                (((contDiffAt_mat_det hfam.at_t.1).sqrt hfam.at_t.det_pos.ne').mul
                  ((contDiffAt_transgressionField hfam i).comp z (contDiffAt_const.prodMk contDiffAt_id))) i)
            exact hcd.continuousAt.congr hev.symm
          · have hev : Fext' j t₀ =ᶠ[𝓝 z] fun _ => 0 := by
              filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hzK] with y hy
              by_cases hyt : y ∈ φ.target
              · have hnot' : φ.symm y ∉ tsupport (ρ j) := fun hm => hy ⟨φ.symm y, hm, φ.right_inv hyt⟩
                simp [Fext', φ, hyt, image_eq_zero_of_notMem_tsupport hnot']
              · simp [Fext', φ, hyt]
            exact continuousAt_const.congr hev.symm
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK_comp
          fun z hz => by
            by_contra hnot; apply hz
            by_cases hyt : z ∈ φ.target
            · have hnot' : φ.symm z ∉ tsupport (ρ j) := fun hm => hnot ⟨φ.symm z, hm, φ.right_inv hyt⟩
              simp [Fext', φ, hyt, image_eq_zero_of_notMem_tsupport hnot']
            · simp [Fext', φ, hyt])
      have hdρW_int : Integrable (dρW j t₀) volume := by
        have hdiv_cont : Continuous (fun z => ∑ i : Fin 4, coordinateDerivative i (Vext j t₀ i) z) :=
          continuous_finset_sum _ fun i _ =>
            (ContinuousLinearMap.apply ℝ ℝ (basisVec i)).continuous.comp ((hV_cd i).continuous_fderiv (by simp))
        have hdiv_cs : HasCompactSupport (fun z => ∑ i : Fin 4, coordinateDerivative i (Vext j t₀ i) z) :=
          HasCompactSupport.of_support_subset_isCompact hK_comp fun z hz => by
            by_contra hnotK; apply hz
            refine Finset.sum_eq_zero fun i _ => ?_
            have hev : Vext j t₀ i =ᶠ[𝓝 z] fun _ => 0 := by
              filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hnotK] with y hy
              by_cases hyt : y ∈ φ.target
              · have hnot' : φ.symm y ∉ tsupport (ρ j) := fun hm => hy ⟨φ.symm y, hm, φ.right_inv hyt⟩
                simp [Vext, φ, hyt, image_eq_zero_of_notMem_tsupport hnot']
              · simp [Vext, φ, hyt]
            rw [coordDeriv_congr hev, coordDeriv_const]
        have hdiv_int : Integrable (fun z => ∑ i : Fin 4, coordinateDerivative i (Vext j t₀ i) z) volume :=
          hdiv_cont.integrable_of_hasCompactSupport hdiv_cs
        have heq : dρW j t₀ = fun z => (∑ i : Fin 4, coordinateDerivative i (Vext j t₀ i) z) - Fext' j t₀ z := by
          ext z; linarith [hpt z]
        rw [heq]
        exact hdiv_int.sub hF'_int
      have hsum_int : (∫ z : Coordinates, Fext' j t₀ z) + (∫ z : Coordinates, dρW j t₀ z) = 0 := by
        rw [← MeasureTheory.integral_add hF'_int hdρW_int]
        simpa [hpt] using hdiv0
      linarith
    -- Step C: Show `∑ j : Fin n, ∫ z, dρW j t₀ z = 0` via chart change-of-variables + `∑ j, ∂_i ρ_j = 0`!
    have hsum_dρW : (∑ j : Fin n, ∫ z : Coordinates, dρW j t₀ z) = 0 := by
      let D (j k : Fin n) (z : Coordinates) : ℝ :=
        ∑ i : Fin 4, coordinateDerivative i (fun y => ρ j ((chartAt Coordinates (p k)).symm y)) z *
          transgressionField (GPath k) t₀ z i
      let T (j k : Fin n) (z : Coordinates) : ℝ :=
        ρ k ((chartAt Coordinates (p k)).symm z) * D j k z * Real.sqrt (GPath k t₀ z).det
      have hD_cont : ∀ j k : Fin n, ContinuousOn (D j k) (chartAt Coordinates (p k)).target := by
        intro j k z hz
        have hfam := hGfam k t₀ hz
        have hcd : ContDiffAt ℝ ∞ (D j k) z :=
          ContDiffAt.sum fun i _ =>
            (contDiffAt_coordDeriv_infty (hρ_cd j k hz) i).mul
              ((contDiffAt_transgressionField hfam i).comp z (contDiffAt_const.prodMk contDiffAt_id))
        exact hcd.continuousAt.continuousWithinAt
      have hD_zero_out : ∀ (j k : Fin n) {z : Coordinates}, z ∈ (chartAt Coordinates (p k)).target →
          (chartAt Coordinates (p k)).symm z ∉ (chartAt Coordinates (p j)).source → D j k z = 0 := by
        intro j k z hz hnot
        let φk := chartAt Coordinates (p k)
        have hnot_supp : φk.symm z ∉ tsupport (ρ j) := fun hm => hnot (hρ j hm)
        have hcont : ContinuousAt φk.symm z := φk.continuousOn_invFun.continuousAt (φk.open_target.mem_nhds hz)
        have hev : (fun y => ρ j (φk.symm y)) =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [hcont.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot_supp)] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [coordDeriv_congr hev, coordDeriv_const, zero_mul]
      have hT_int : ∀ j k : Fin n, IntegrableOn (T j k) (chartAt Coordinates (p k)).target := by
        intro j k
        let φk := chartAt Coordinates (p k)
        let Kk : Set Coordinates := φk '' tsupport (ρ k)
        have hK_sub : Kk ⊆ φk.target := by rintro z ⟨x, hx, rfl⟩; exact φk.map_source (hρ k hx)
        have hK_comp : IsCompact Kk :=
          (isClosed_tsupport _).isCompact.image_of_continuousOn (φk.continuousOn.mono (hρ k))
        have hcont : ContinuousOn (T j k) φk.target := by
          have h1 : ContinuousOn (fun z => ρ k (φk.symm z)) φk.target :=
            (ρ k).contMDiff.continuous.comp_continuousOn φk.continuousOn_invFun
          have h2 : ContinuousOn (fun z => Real.sqrt (GPath k t₀ z).det) φk.target := by
            intro z hz
            have hsm := chartMetric_isSmoothMetricAt (gPath t₀) (p k) hz
            exact (Real.continuous_sqrt.continuousAt.comp (contDiffAt_mat_det hsm.1).continuousAt).continuousWithinAt
          exact (h1.mul (hD_cont j k)).mul h2
        have hK_int : IntegrableOn (T j k) Kk := (hcont.mono hK_sub).integrableOn_compact hK_comp
        have hdiff_int : IntegrableOn (T j k) (φk.target \ Kk) :=
          (MeasureTheory.integrableOn_zero (s := φk.target \ Kk)).congr_fun
            (fun z ⟨hz, hzK⟩ => by
              have hnot : φk.symm z ∉ tsupport (ρ k) := fun hm => hzK ⟨φk.symm z, hm, φk.right_inv hz⟩
              have h0 : ρ k (φk.symm z) = 0 := image_eq_zero_of_notMem_tsupport hnot
              simp [T, φk, h0])
            (φk.open_target.measurableSet.diff hK_comp.measurableSet)
        rw [← Set.union_diff_cancel hK_sub]
        exact hK_int.union hdiff_int
      have hD_inv : ∀ (j k : Fin n) {x : M},
          x ∈ (chartAt Coordinates (p j)).source → x ∈ (chartAt Coordinates (p k)).source →
          D j k (chartAt Coordinates (p k) x) = D j j (chartAt Coordinates (p j) x) := by
        intro j k x hxj hxk
        let φj := chartAt Coordinates (p j)
        let φk := chartAt Coordinates (p k)
        let τ : Coordinates → Coordinates := fun y => φj (φk.symm y)
        let y₀ := φk x
        have hτy₀ : τ y₀ = φj x := by simp [τ, y₀, φk.left_inv hxk]
        obtain ⟨hτ_ev, hJ, hrel₀⟩ := chartMetric_transition_pullback g₀ (p j) (p k) hxj hxk
        obtain ⟨_, _, hrel₁⟩ := chartMetric_transition_pullback g₁ (p j) (p k) hxj hxk
        have hrel_fam : ∀ᶠ q : ℝ × Coordinates in 𝓝 (t₀, y₀),
            GPath k q.1 q.2 = (jacobianMat τ q.2)ᵀ * GPath j q.1 (τ q.2) * jacobianMat τ q.2 := by
          filter_upwards [continuousAt_snd.eventually hrel₀, continuousAt_snd.eventually hrel₁] with q hq0 hq1
          ext a b
          dsimp only [GPath, gPath]
          rw [chartMetric_convex, chartMetric_convex]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
          have h0ab := congrFun (congrFun hq0 a) b
          have h1ab := congrFun (congrFun hq1 a) b
          simp only [Matrix.mul_apply, Matrix.transpose_apply] at h0ab h1ab
          rw [h0ab, h1ab]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => by dsimp only [τ]; ring
        have hfam_j : IsSmoothMetricFamilyAt (GPath j) t₀ (τ y₀) := by
          rw [hτy₀]; exact hGfam j t₀ (φj.map_source hxj)
        have hW_pb : ∀ i : Fin 4, transgressionField (GPath k) t₀ y₀ i =
            ∑ m : Fin 4, (jacobianMat τ y₀)⁻¹ i m * transgressionField (GPath j) t₀ (τ y₀) m := fun i =>
          transgressionField_pullback hτ_ev hJ hfam_j hrel_fam i
        have hρ_eq : (fun y => ρ j (φk.symm y)) =ᶠ[𝓝 y₀] fun y => ρ j (φj.symm (τ y)) := by
          have hcont : ContinuousAt φk.symm y₀ := φk.continuousOn_invFun.continuousAt (φk.open_target.mem_nhds (φk.map_source hxk))
          filter_upwards [hcont.eventually (φj.open_source.mem_nhds (by simpa [y₀, φk.left_inv hxk] using hxj))] with y hy
          dsimp only [τ]
          rw [φj.left_inv hy]
        have hdρ : ∀ i : Fin 4, coordinateDerivative i (fun y => ρ j (φk.symm y)) y₀ =
            ∑ a : Fin 4, jacobianMat τ y₀ a i * coordinateDerivative a (fun w => ρ j (φj.symm w)) (τ y₀) := by
          intro i
          rw [coordDeriv_congr hρ_eq]
          exact coordDeriv_comp ((hρ_cd j j (by rw [hτy₀]; exact φj.map_source hxj)).differentiableAt (by simp))
            (hτ_ev.self_of_nhds.differentiableAt (by simp))
        have hJK : ∀ a m : Fin 4, ∑ i : Fin 4, jacobianMat τ y₀ a i * (jacobianMat τ y₀)⁻¹ i m =
            (1 : Matrix (Fin 4) (Fin 4) ℝ) a m := by
          intro a m
          have h1 := Matrix.mul_nonsing_inv (jacobianMat τ y₀) (isUnit_iff_ne_zero.mpr hJ)
          exact congrFun (congrFun h1 a) m
        dsimp only [D]
        change (∑ i : Fin 4, coordinateDerivative i (fun y => ρ j (φk.symm y)) y₀ *
            transgressionField (GPath k) t₀ y₀ i) =
          ∑ i : Fin 4, coordinateDerivative i (fun y => ρ j (φj.symm y)) (φj x) *
            transgressionField (GPath j) t₀ (φj x) i
        simp_rw [hdρ, hW_pb]
        calc (∑ i : Fin 4, (∑ a : Fin 4, jacobianMat τ y₀ a i * coordinateDerivative a (fun w => ρ j (φj.symm w)) (τ y₀)) *
              (∑ m : Fin 4, (jacobianMat τ y₀)⁻¹ i m * transgressionField (GPath j) t₀ (τ y₀) m))
            = ∑ a : Fin 4, ∑ m : Fin 4, (∑ i : Fin 4, jacobianMat τ y₀ a i * (jacobianMat τ y₀)⁻¹ i m) *
                (coordinateDerivative a (fun w => ρ j (φj.symm w)) (τ y₀) * transgressionField (GPath j) t₀ (τ y₀) m) := by
              have hexp : ∀ i : Fin 4,
                  (∑ a : Fin 4, jacobianMat τ y₀ a i * coordinateDerivative a (fun w => ρ j (φj.symm w)) (τ y₀)) *
                  (∑ m : Fin 4, (jacobianMat τ y₀)⁻¹ i m * transgressionField (GPath j) t₀ (τ y₀) m) =
                  ∑ a : Fin 4, ∑ m : Fin 4, jacobianMat τ y₀ a i * (jacobianMat τ y₀)⁻¹ i m *
                    (coordinateDerivative a (fun w => ρ j (φj.symm w)) (τ y₀) * transgressionField (GPath j) t₀ (τ y₀) m) := by
                intro i; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
              simp_rw [hexp]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]
          _ = ∑ a : Fin 4, coordinateDerivative a (fun w => ρ j (φj.symm w)) (τ y₀) *
                transgressionField (GPath j) t₀ (τ y₀) a := by
              simp_rw [hJK]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_eq_single a]
              · simp [Matrix.one_apply_eq]
              · intro m _ hm; simp [Matrix.one_apply_ne (Ne.symm hm)]
              · intro h'; exact (h' (Finset.mem_univ _)).elim
          _ = _ := by rw [hτy₀]
      have hchange : ∀ j : Fin n, (∫ z : Coordinates, dρW j t₀ z) =
          ∑ k : Fin n, ∫ z in (chartAt Coordinates (p k)).target, T j k z := by
        intro j
        let φj := chartAt Coordinates (p j)
        let Kj : Set Coordinates := φj '' tsupport (ρ j)
        have hKj_sub : Kj ⊆ φj.target := by rintro z ⟨x, hx, rfl⟩; exact φj.map_source (hρ j hx)
        have hKj_comp : IsCompact Kj :=
          (isClosed_tsupport _).isCompact.image_of_continuousOn (φj.continuousOn.mono (hρ j))
        rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := φj.target)
          (fun z hz => by simp [dρW, φj, hz])]
        -- Split `dρW j t₀ z = ∑ k, ρ k (φj.symm z) * D j j z * √(det G_j)` on `φj.target`!
        have hsum_int_k : ∀ k : Fin n, IntegrableOn (fun z => ρ k (φj.symm z) * D j j z * Real.sqrt (GPath j t₀ z).det)
            φj.target := by
          intro k
          have hcont : ContinuousOn (fun z => ρ k (φj.symm z) * D j j z * Real.sqrt (GPath j t₀ z).det) φj.target := by
            have h1 : ContinuousOn (fun z => ρ k (φj.symm z)) φj.target :=
              (ρ k).contMDiff.continuous.comp_continuousOn φj.continuousOn_invFun
            have h2 : ContinuousOn (fun z => Real.sqrt (GPath j t₀ z).det) φj.target := by
              intro z hz
              have hsm := chartMetric_isSmoothMetricAt (gPath t₀) (p j) hz
              exact (Real.continuous_sqrt.continuousAt.comp (contDiffAt_mat_det hsm.1).continuousAt).continuousWithinAt
            exact (h1.mul (hD_cont j j)).mul h2
          have hK_int : IntegrableOn (fun z => ρ k (φj.symm z) * D j j z * Real.sqrt (GPath j t₀ z).det) Kj :=
            (hcont.mono hKj_sub).integrableOn_compact hKj_comp
          have hdiff_int : IntegrableOn (fun z => ρ k (φj.symm z) * D j j z * Real.sqrt (GPath j t₀ z).det)
              (φj.target \ Kj) :=
            (MeasureTheory.integrableOn_zero (s := φj.target \ Kj)).congr_fun
              (fun z ⟨hz, hzK⟩ => by
                have hnot : φj.symm z ∉ tsupport (ρ j) := fun hm => hzK ⟨φj.symm z, hm, φj.right_inv hz⟩
                have hcont_inv : ContinuousAt φj.symm z := φj.continuousOn_invFun.continuousAt (φj.open_target.mem_nhds hz)
                have hev : (fun y => ρ j (φj.symm y)) =ᶠ[𝓝 z] fun _ => 0 := by
                  filter_upwards [hcont_inv.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)] with y hy
                  exact image_eq_zero_of_notMem_tsupport hy
                have hD0 : D j j z = 0 := Finset.sum_eq_zero fun i _ => by
                  rw [coordDeriv_congr hev, coordDeriv_const, zero_mul]
                simp [hD0])
              (φj.open_target.measurableSet.diff hKj_comp.measurableSet)
          rw [← Set.union_diff_cancel hKj_sub]
          exact hK_int.union hdiff_int
        have hsplit_k : (∫ z in φj.target, dρW j t₀ z) =
            ∑ k : Fin n, ∫ z in φj.target, ρ k (φj.symm z) * D j j z * Real.sqrt (GPath j t₀ z).det := by
          rw [← MeasureTheory.integral_finset_sum _ (fun k _ => hsum_int_k k)]
          refine MeasureTheory.setIntegral_congr_fun φj.open_target.measurableSet fun z hz => ?_
          have hsum1 : ∑ k : Fin n, ρ k (φj.symm z) = 1 := by
            simpa [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ (φj.symm z))
          simp only [dρW, φj, hz, ↓reduceIte, ← Finset.sum_mul, hsum1, one_mul]; rfl
        rw [hsplit_k]
        refine Finset.sum_congr rfl fun k _ => ?_
        let φk := chartAt Coordinates (p k)
        let τ : Coordinates → Coordinates := fun y => φj (φk.symm y)
        let s : Set Coordinates := φk '' (φj.source ∩ φk.source)
        have hs_meas : MeasurableSet s :=
          chartAt_image_measurable (p k) (φj.open_source.measurableSet.inter φk.open_source.measurableSet)
            Set.inter_subset_right
        have hτ_img : τ '' s = φj '' (φj.source ∩ φk.source) := by
          ext z; simp only [Set.mem_image, s, τ]
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by simp [φk.left_inv hx.2]⟩
          · rintro ⟨x, hx, rfl⟩; exact ⟨φk x, ⟨x, hx, rfl⟩, by simp [φk.left_inv hx.2]⟩
        have hτ_img_meas : MeasurableSet (τ '' s) := by
          rw [hτ_img]
          exact chartAt_image_measurable (p j) (φj.open_source.measurableSet.inter φk.open_source.measurableSet)
            Set.inter_subset_left
        have hτ_img_sub : τ '' s ⊆ φj.target := by
          rw [hτ_img]; rintro z ⟨x, hx, rfl⟩; exact φj.map_source hx.1
        have hs_sub : s ⊆ φk.target := by
          rintro z ⟨x, hx, rfl⟩; exact φk.map_source hx.2
        have hτ_inj : Set.InjOn τ s := by
          rintro y₁ ⟨x₁, hx₁, rfl⟩ y₂ ⟨x₂, hx₂, rfl⟩ hEq
          simp only [τ, φk.left_inv hx₁.2, φk.left_inv hx₂.2] at hEq
          rw [φj.injOn hx₁.1 hx₂.1 hEq]
        have hτ_fd : ∀ y ∈ s, HasFDerivWithinAt τ (fderiv ℝ τ y) s y := by
          rintro y ⟨x, hx, rfl⟩
          obtain ⟨hτ_ev, _, _⟩ := chartMetric_transition_pullback (gPath t₀) (p j) (p k) hx.1 hx.2
          exact (hτ_ev.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
        -- Shrink `φj.target` to `τ '' s`, apply Jacobian change of variables, then extend `s` to `φk.target`!
        have hL_sh : (∫ z in φj.target, ρ k (φj.symm z) * D j j z * Real.sqrt (GPath j t₀ z).det) =
            ∫ z in τ '' s, ρ k (φj.symm z) * D j j z * Real.sqrt (GPath j t₀ z).det := by
          refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero φj.open_target.measurableSet hτ_img_sub ?_
          intro z hz
          have hnot : φj.symm z ∉ φk.source := fun hmem =>
            hz.2 (by rw [hτ_img]; exact ⟨φj.symm z, ⟨φj.map_target hz.1, hmem⟩, φj.right_inv hz.1⟩)
          have h0 : ρ k (φj.symm z) = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hnot (hρ k hm))
          simp [h0]
        rw [hL_sh, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hs_meas hτ_fd hτ_inj]
        have hpt_s : ∀ y ∈ s, |(fderiv ℝ τ y).det| •
            (ρ k (φj.symm (τ y)) * D j j (τ y) * Real.sqrt (GPath j t₀ (τ y)).det) = T j k y := by
          rintro y ⟨x, hx, rfl⟩
          obtain ⟨_, _, hrel⟩ := chartMetric_transition_pullback (gPath t₀) (p j) (p k) hx.1 hx.2
          have hτx : τ (φk x) = φj x := by simp [τ, φk.left_inv hx.2]
          have hdet_eq : (GPath k t₀ (φk x)).det = (jacobianMat τ (φk x)).det ^ 2 * (GPath j t₀ (φj x)).det := by
            have hr0 := hrel.self_of_nhds
            change chartMetric (gPath t₀) (p k) (φk x) = (jacobianMat τ (φk x))ᵀ * chartMetric (gPath t₀) (p j) (τ (φk x)) * jacobianMat τ (φk x) at hr0
            rw [show GPath k t₀ (φk x) = chartMetric (gPath t₀) (p k) (φk x) from rfl, hr0,
              Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hτx]; ring
          have hsq_eq : Real.sqrt (GPath k t₀ (φk x)).det =
              |(jacobianMat τ (φk x)).det| * Real.sqrt (GPath j t₀ (φj x)).det := by
            rw [hdet_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
          have hD_eq : D j k (φk x) = D j j (φj x) := hD_inv j k hx.1 hx.2
          simp only [smul_eq_mul, T, φk, fderiv_det_eq_jacobianMat_det, hτx, φj.left_inv hx.1,
            (chartAt Coordinates (p k)).left_inv hx.2, hsq_eq, hD_eq]
          ring
        rw [MeasureTheory.setIntegral_congr_fun hs_meas hpt_s]
        symm
        refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero φk.open_target.measurableSet hs_sub ?_
        intro z hz
        have hnot : φk.symm z ∉ φj.source := fun hmem =>
          hz.2 ⟨φk.symm z, ⟨hmem, φk.map_target hz.1⟩, φk.right_inv hz.1⟩
        have h0 : D j k z = 0 := hD_zero_out j k hz.1 hnot
        simp [T, h0]
      simp_rw [hchange]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← MeasureTheory.integral_finset_sum _ (fun j _ => hT_int j k)]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
      let φk := chartAt Coordinates (p k)
      have hsum_dρ : ∀ i : Fin 4, (∑ j : Fin n, coordinateDerivative i (fun y => ρ j (φk.symm y)) z) = 0 := by
        intro i
        rw [← coordDeriv_sum Finset.univ (fun j _ => (hρ_cd j k hz).differentiableAt (by simp))]
        have h1 : (fun y => ∑ j : Fin n, ρ j (φk.symm y)) = fun _ => (1 : ℝ) := by
          ext y; simpa [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ (φk.symm y))
        rw [h1, coordDeriv_const]
      dsimp only [T, D]
      have hfact : (∑ j : Fin n, ρ k (φk.symm z) *
          (∑ i : Fin 4, coordinateDerivative i (fun y => ρ j (φk.symm y)) z *
            transgressionField (GPath k) t₀ z i) * Real.sqrt (GPath k t₀ z).det) =
          ρ k (φk.symm z) * Real.sqrt (GPath k t₀ z).det *
            ∑ i : Fin 4, (∑ j : Fin n, coordinateDerivative i (fun y => ρ j (φk.symm y)) z) *
              transgressionField (GPath k) t₀ z i := by
        rw [Finset.mul_sum]
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hfact]
      simp [hsum_dρ]
    have hI_d := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) (fun j _ => hj_deriv j)
    have hEqI : I = fun t => ∑ j : Fin n, ∫ z : Coordinates, Fext j t z := funext hI_eq
    rw [hEqI]
    have hval0 : (∑ j : Fin n, ∫ z : Coordinates, Fext' j t₀ z) = 0 := by
      simp_rw [hj_ibp, Finset.sum_neg_distrib, hsum_dρW, neg_zero]
    rwa [hval0] at hI_d
  have hconst : I Real.pi = I 0 :=
    is_const_of_deriv_eq_zero (fun t => (hI_deriv t).differentiableAt) (fun t => (hI_deriv t).deriv) Real.pi 0
  have hcm0 : ∀ q : M, chartMetric (gPath 0) q = chartMetric g₀ q := fun q => by
    ext z i j; simp [gPath, chartMetric_convex, interpAlpha]
  have hcm1 : ∀ q : M, chartMetric (gPath Real.pi) q = chartMetric g₁ q := fun q => by
    ext z i j; simp [gPath, chartMetric_convex, interpAlpha]
  have hI0 : I 0 = integrateMetric p g₀ gaussBonnetDensity := by
    dsimp only [I]; unfold integrateMetric; simp_rw [hcm0]
  have hI1 : I Real.pi = integrateMetric p g₁ gaussBonnetDensity := by
    dsimp only [I]; unfold integrateMetric; simp_rw [hcm1]
  linarith

end ManifoldIntegration

end

end OMA.P_arxiv_2103_05659_R1_H1_R1_H2

open OMA.S_arxiv_2103_05659 OMA.P_arxiv_2103_05659_R1_H1_R1_H2
open scoped Manifold

/-- Complete proof of `arxiv-2103.05659.R1.H1.R1.H2`: universal Gromov minimal-volume lower bound
    `C₁⁻¹ * eulerCharacteristic p g ≤ minVol p` for all closed Einstein 4-manifolds via 4D
    Chern–Gauss–Bonnet transgression and Berger's curvature bound. -/
theorem OMA.solution : OMA.R_arxiv_2103_05659_R1_H1_R1.H2 := by
  refine ⟨150, by norm_num, ?_⟩
  intro M _ _ _ _ _ _ g hEin n _ p hcov _ _
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  -- Step 1: Nonemptiness of the set of unit-sectional-curvature volumes.
  obtain ⟨g₀, hg₀⟩ := exists_unitSectional_metric g
  have hne : {v : ℝ | ∃ g' : SmoothMetric M,
      HasUnitSectionalBound g' ∧ v = integrateMetric p g' (fun _ _ => 1)}.Nonempty :=
    ⟨integrateMetric p g₀ (fun _ _ => 1), g₀, hg₀, rfl⟩
  -- Step 2: Apply `le_csInf`!
  unfold minVol
  refine le_csInf hne ?_
  rintro v ⟨g', hg', rfl⟩
  -- Step 3: On Einstein `g`, `eulerCharacteristic p g = integrateMetric p g gaussBonnetDensity / (32 π^2)`.
  rcases hEin with ⟨c, hc⟩
  have hEin_eq : integrateMetric p g curvatureNormSq = integrateMetric p g gaussBonnetDensity := by
    unfold integrateMetric
    refine Finset.sum_congr rfl fun i _ => ?_
    let φ := chartAt Coordinates (p i)
    have hmeas : MeasurableSet (φ '' chartPiece p i) :=
      chartAt_image_measurable (p i) (chartPiece_measurable p i) Set.diff_subset
    refine MeasureTheory.setIntegral_congr_fun hmeas fun z hz => ?_
    rcases hz with ⟨x, hxi, rfl⟩
    obtain ⟨hτ, hJ, hrel⟩ := chartMetric_transition_pullback g x (p i)
      (mem_chart_source Coordinates x) hxi.1
    have hτx : (chartAt Coordinates x) (φ.symm (φ x)) = chartAt Coordinates x x := by
      simp [φ.left_inv hxi.1]
    have hsm_x := chartMetric_isSmoothMetricAt g x ((chartAt Coordinates x).map_source (mem_chart_source Coordinates x))
    have hsm_i := chartMetric_isSmoothMetricAt g (p i) (φ.map_source hxi.1)
    have hEin_i : ∀ j k, ricciTensor (chartMetric g (p i)) (φ x) j k = c * chartMetric g (p i) (φ x) j k :=
      einstein_pullback hτ hJ (by rw [hτx]; exact hsm_x) hrel (by rw [hτx]; exact hc x)
    rw [gaussBonnetDensity_eq_curvatureNormSq_of_einstein hsm_i hEin_i]
  -- Step 4: Gauss-Bonnet invariance `integrateMetric p g gaussBonnetDensity = integrateMetric p g' gaussBonnetDensity`!
  have hGB_inv : integrateMetric p g gaussBonnetDensity = integrateMetric p g' gaussBonnetDensity :=
    integrateMetric_gaussBonnet_eq p hcov g g'
  -- Step 5: Pointwise Berger bound `gaussBonnetDensity (chartMetric g' (p j)) z ≤ 4608` via partition of unity!
  have hGB_le : integrateMetric p g' gaussBonnetDensity ≤ 4608 * integrateMetric p g' (fun _ _ => 1) := by
    obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡 4) isClosed_univ
      (fun i : Fin n => (chartAt Coordinates (p i)).source)
      (fun i => (chartAt Coordinates (p i)).open_source)
      (by rw [hcov])
    rw [integrateMetric_eq_sum_partition p hcov ρ hρ g' gaussBonnetDensity
          (fun j => gaussBonnetDensity_continuousOn_chart g' (p j))
          (fun i j x hx => gaussBonnetDensity_chart_invariant g' (p i) (p j) hx.1 hx.2),
        integrateMetric_eq_sum_partition p hcov ρ hρ g' (fun _ _ => 1)
          (fun _ => continuousOn_const) (fun _ _ _ _ => rfl),
        Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    let φ := chartAt Coordinates (p j)
    let K : Set Coordinates := φ '' tsupport (ρ j)
    have hK_sub : K ⊆ φ.target := by rintro z ⟨x, hx, rfl⟩; exact φ.map_source (hρ j hx)
    have hK_comp : IsCompact K :=
      (isClosed_tsupport _).isCompact.image_of_continuousOn (φ.continuousOn.mono (hρ j))
    have hint_of : ∀ (F : MetricCoefficients → Coordinates → ℝ),
        ContinuousOn (fun z => F (chartMetric g' (p j)) z) φ.target →
        MeasureTheory.IntegrableOn (fun z => ρ j (φ.symm z) * F (chartMetric g' (p j)) z *
          Real.sqrt (chartMetric g' (p j) z).det) φ.target := by
      intro F hFc
      have hcont : ContinuousOn (fun z => ρ j (φ.symm z) * F (chartMetric g' (p j)) z *
          Real.sqrt (chartMetric g' (p j) z).det) φ.target := by
        have h1 : ContinuousOn (fun z => ρ j (φ.symm z)) φ.target :=
          (ρ j).contMDiff.continuous.comp_continuousOn φ.continuousOn_invFun
        have h2 : ContinuousOn (fun z => Real.sqrt (chartMetric g' (p j) z).det) φ.target := by
          intro z hz
          have hsm := chartMetric_isSmoothMetricAt g' (p j) hz
          exact (Real.continuous_sqrt.continuousAt.comp (contDiffAt_mat_det hsm.1).continuousAt).continuousWithinAt
        exact (h1.mul hFc).mul h2
      have hK_int := (hcont.mono hK_sub).integrableOn_compact (μ := MeasureTheory.volume) hK_comp
      have hdiff_int : MeasureTheory.IntegrableOn
          (fun z => ρ j (φ.symm z) * F (chartMetric g' (p j)) z *
            Real.sqrt (chartMetric g' (p j) z).det) (φ.target \ K) MeasureTheory.volume :=
        (MeasureTheory.integrableOn_zero (s := φ.target \ K) (μ := MeasureTheory.volume)).congr_fun
          (fun z ⟨hz, hzK⟩ => by
            have hnot : φ.symm z ∉ tsupport (ρ j) := fun hm => hzK ⟨φ.symm z, hm, φ.right_inv hz⟩
            have h0 : ρ j (φ.symm z) = 0 := image_eq_zero_of_notMem_tsupport hnot
            simp [h0])
          (φ.open_target.measurableSet.diff hK_comp.measurableSet)
      rw [← Set.union_diff_cancel hK_sub]
      exact hK_int.union hdiff_int
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on
      (hint_of gaussBonnetDensity (gaussBonnetDensity_continuousOn_chart g' (p j)))
      ((hint_of (fun _ _ => 1) continuousOn_const).const_mul 4608)
      φ.open_target.measurableSet fun z hz => ?_
    let x := φ.symm z
    have hx : x ∈ φ.source := φ.map_target hz
    have hφx : φ x = z := φ.right_inv hz
    obtain ⟨hτ, hJ, hrel⟩ := chartMetric_transition_pullback g' x (p j) (mem_chart_source Coordinates x) hx
    have hτz : (chartAt Coordinates x) (φ.symm z) = chartAt Coordinates x x := rfl
    have hsm_x := chartMetric_isSmoothMetricAt g' x ((chartAt Coordinates x).map_source (mem_chart_source Coordinates x))
    have hsm_j := chartMetric_isSmoothMetricAt g' (p j) hz
    have hsec_j := unitSectional_pullback (by rwa [hφx] at hτ) (by rwa [hφx] at hJ)
      (by rw [hτz]; exact hsm_x) (by rwa [hφx] at hrel) (by rw [hτz]; exact hg' x)
    have hgb_bd : gaussBonnetDensity (chartMetric g' (p j)) z ≤ 4608 :=
      gaussBonnetDensity_le_of_unitSectional hsm_j hsec_j
    have hρ_nn : 0 ≤ ρ j (φ.symm z) := ρ.nonneg j (φ.symm z)
    have hsq_nn : 0 ≤ Real.sqrt (chartMetric g' (p j) z).det := Real.sqrt_nonneg _
    have hprod_nn : 0 ≤ ρ j (φ.symm z) * Real.sqrt (chartMetric g' (p j) z).det := mul_nonneg hρ_nn hsq_nn
    nlinarith
  -- Step 6: `4608 / (32 * π^2) ≤ 150` since `π > 3`!
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have h32 : (288 : ℝ) < 32 * Real.pi ^ 2 := by nlinarith
  unfold eulerCharacteristic
  rw [hEin_eq, hGB_inv]
  have hvol_nn : 0 ≤ integrateMetric p g' (fun _ _ => 1) := by
    unfold integrateMetric
    exact Finset.sum_nonneg fun i _ => MeasureTheory.setIntegral_nonneg
      (chartAt_image_measurable (p i) (chartPiece_measurable p i) Set.diff_subset)
      (fun z _ => by simp [Real.sqrt_nonneg])
  have h1 : integrateMetric p g' gaussBonnetDensity / (32 * Real.pi ^ 2) ≤
      (4608 * integrateMetric p g' (fun _ _ => 1)) / (32 * Real.pi ^ 2) :=
    div_le_div_of_nonneg_right hGB_le (by positivity)
  have h2 : (150 : ℝ)⁻¹ * ((4608 * integrateMetric p g' (fun _ _ => 1)) / (32 * Real.pi ^ 2)) ≤
      integrateMetric p g' (fun _ _ => 1) := by
    have hcoeff : (150 : ℝ)⁻¹ * (4608 / (32 * Real.pi ^ 2)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (by positivity)]
      linarith
    have hrw : (150 : ℝ)⁻¹ * ((4608 * integrateMetric p g' (fun _ _ => 1)) / (32 * Real.pi ^ 2)) =
        ((150 : ℝ)⁻¹ * (4608 / (32 * Real.pi ^ 2))) * integrateMetric p g' (fun _ _ => 1) := by ring
    rw [hrw]
    nlinarith
  calc (150 : ℝ)⁻¹ * (integrateMetric p g' gaussBonnetDensity / (32 * Real.pi ^ 2))
      ≤ (150 : ℝ)⁻¹ * ((4608 * integrateMetric p g' (fun _ _ => 1)) / (32 * Real.pi ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ integrateMetric p g' (fun _ _ => 1) := h2
