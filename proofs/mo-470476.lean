import OMAStatements.S_mo_470476
import Mathlib

-- Problem: mo-470476
-- Upstream: https://mathoverflow.net/questions/470476
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_470476 Finset

lemma fs n (f : Fin n → ℤ) : finSum n f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n h => rw [finSum, h, Fin.sum_univ_castSucc]; rfl

lemma ev {n M} (h : IsSymmetric n M) (d : ∀ i, 2 ∣ M i i) : IsEvenLattice n M := fun v => by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
  simp only [quadForm, bilinForm, fs, mul_sum, ← sum_product', Int.cast_sum]
  refine sum_involution (fun p _ => (p.2, p.1)) (fun p _ => ?_) (fun p _ i j => i ?_) (by simp) (by simp)
  · simp [h p.2, mul_left_comm, mul_comm, CharTwo.add_self_eq_zero]
  · obtain ⟨a, b⟩ := p
    obtain rfl : b = a := congrArg Prod.fst j
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (d b)
    simp [show (M b b : ZMod 2) = 0 from this]

lemma prim {m} {c : Fin 4 → Fin m → ℤ} (b : Fin 4 → List ℤ) (e : ∀ i j, ∑ r : Fin m, (b i).getD r 0 * c j r = if i = j then 1 else 0)
    k (v : Fin 4 → ℤ) (_ : k ≠ 0) (h : ∀ r, k ∣ finSum 4 fun i => v i * c i r) i : k ∣ v i := by
  have : v i = ∑ r : Fin m, (b i).getD r 0 * finSum 4 fun j => v j * c j r := by
    simp_rw [fs, mul_sum]
    rw [sum_comm]
    simp_rw [mul_left_comm, ← mul_sum, e]
    simp
  rw [this]
  exact dvd_sum fun r _ => (h r).mul_left _

lemma det {M} (h : IsUnimodular 4 M) : det4 M = 1 ∨ det4 M = -1 := by
  obtain ⟨N, h, -⟩ := h
  refine Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (det4 N) ?_)
  have : det4 (matMul 4 M N) = det4 M * det4 N := by
    simp only [det4, det3, matMul, fs, Fin.sum_univ_four]
    ring
  rw [← this, h]
  decide

theorem t1 : IsUnimodular 22 k3LatticeMat := ⟨fun i j => if i.1 < 6 ∨ j.1 < 6 then k3LatticeMat i j else if i.1 < 14 ↔ j.1 < 14 then
   -(73189775524962887498694481329637501763546630423351016386134581585473990752832171874913754800160 / 31^((i.1-6)%8*8+(j.1-6)%8) % 31) else 0, by decide +kernel, by decide +kernel⟩

theorem t2 : HasHodgeSignature 4 targetMat := ⟨![![1,1,-4,0], ![1,-1,-2,0], ![0,0,1,1], ![0,0,1,-1]], ![![1,1,3,3], ![1,-1,1,1], ![0,0,1,1], ![0,0,1,-1]], 2, ![2,-2,-12,-4], by decide +kernel⟩

theorem t3 (v : Fin 4 → ℤ) (h : bilinForm 4 targetMat (fun _ => 1) v = 0) (n : ∃ i, v i ≠ 0) : quadForm 4 targetMat v < 0 := by
  contrapose! n
  simp [quadForm, bilinForm, fs, Fin.sum_univ_four, targetMat] at *
  have : v 1^2 + v 2^2 + v 3^2 ≤ 0 := by nlinarith [sq_nonneg (v 1 + v 2 + v 3), mul_eq_zero_of_left h (v 1 + v 2 + v 3)]
  have a : v 1 = 0 := by nlinarith
  have b : v 2 = 0 := by nlinarith
  have c : v 3 = 0 := by nlinarith
  simp [Fin.forall_fin_succ, *] at *
  omega

theorem t4 r : IsSymmetric (r+1) (blP2Mat r) ∧ IsUnimodular (r+1) (blP2Mat r) ∧ HasHodgeSignature (r+1) (blP2Mat r) := by
  have h : matMul (r+1) (blP2Mat r) (blP2Mat r) = matId (r+1) := by
    ext i j
    simp [matMul, fs, blP2Mat, matId]
    grind
  refine ⟨fun i j => by grind [blP2Mat], ⟨_, h, h⟩, matId _, matId _, 1, fun i => if i.1 = 0 then 1 else -1, by simp, ?_, ?_, ?_, by grind⟩ <;> ext i j <;> simp [matMul, fs, matId, matScale, matTranspose, matDiag, blP2Mat] <;> grind

theorem OMA.solution : type_of% @OMA.S_mo_470476.main := by
  have s : IsSymmetric 4 targetMat := by unfold IsSymmetric; decide
  have t : IsSymmetric 22 k3LatticeMat := by unfold IsSymmetric; decide +kernel
  exact ⟨⟨s, ev s (by decide), by decide, fun h => by have := det h; revert this; decide, t2, by decide, t3⟩,
    ⟨fun i j => (![[1], [1,1,-1,-1], [1,1,0,0,-1,-1], [1,1,0,0,0,0,-1,-1]] i).getD j 0,
      ⟨by decide +kernel, prim ![[1,0,1,0,1,0,1], [0,0,-1], [0,0,0,0,-1], [0,0,0,0,0,0,-1]] (by decide +kernel)⟩, by decide +kernel⟩,
    ⟨fun i j => (![[1,0,-1], [1,0,0,-1], [2,-1,-1,0,-1,-1], [2,-1,-1,0,0,0,-1,-1]] i).getD j 0,
      ⟨by decide +kernel, prim ![[0,0,-1,0,1,0,1], [0,0,0,-1], [0,0,0,0,-1], [0,0,0,0,0,0,-1]] (by decide +kernel)⟩, by decide +kernel⟩,
    ⟨t, ev t (by decide +kernel), t1, fun i j => (![[1,0,0,1,0,1], [0,0,1,0,0,2], [0,0,0,0,1], [0,1,0,2,0,2]] i).getD j 0,
      by decide +kernel, prim ![[1], [0,0,1], [0,0,0,0,1], [0,1]] (by decide +kernel)⟩, fun _ => det, t4⟩
