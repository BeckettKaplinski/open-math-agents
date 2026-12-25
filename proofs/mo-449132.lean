import OMAStatements.S_mo_449132
import Mathlib
-- Both root data are the type A datum g n (roots e_i - e_(i+1)) and both matrix algebras come from one model on
-- (n+1) x (n+1) matrices with E_i, F_i matrix units; the Casimir is central by a linear computation in a ring.
open OMA.S_mo_449132 Matrix

variable {r n : ℕ} {D : RootDatum r n} {v : ℚ} {A : Type}

lemma fold {B} [AddCommMonoid B] (f : Fin r → B) : (List.finRange r).foldl (fun a i => a + f i) 0 = ∑ i, f i := by
  rw [Fin.sum_univ_def, List.sum_eq_foldl, List.foldl_map]

lemma zp (a : ℚ) (m : ℤ) : ratZPow a m = a ^ m := by
  have p k : ratNPow a k = a ^ k := by induction k <;> simp_all [ratNPow, pow_succ']
  cases m <;> simp [ratZPow, p, zpow_negSucc]

lemma pair (i j) : cPair (ssCoroot D i) (D.simpleRoot j) = D.d i * cartanEntry D i j := by
  simp only [ssCoroot, cSmul, cartanEntry, cPair, fold, Finset.mul_sum, mul_assoc]

section
variable (Q : ReductiveQGAlg D v A)

lemma invK (m) : Q.mul (Q.K (cNeg m)) (Q.K m) = Q.one ∧ Q.mul (Q.K m) (Q.K (cNeg m)) = Q.one := by
  constructor <;> rw [Q.K_add, ← Q.K_zero] <;> congr 1 <;> funext i <;> simp [cAdd, cNeg, cZero]

lemma move {m x a} (h : Q.mul (Q.mul (Q.K m) x) (Q.K (cNeg m)) = Q.smul a x) :
    Q.mul (Q.K m) x = Q.smul a (Q.mul x (Q.K m)) ∧ Q.mul x (Q.K (cNeg m)) = Q.smul a (Q.mul (Q.K (cNeg m)) x) := by
  rw [← Q.smul_mul_left, ← Q.smul_mul_right, ← h, Q.mul_assoc _ (Q.K (cNeg m)), (invK Q m).1, Q.mul_one, ← Q.mul_assoc, ← Q.mul_assoc, (invK Q m).1, Q.one_mul]
  exact ⟨rfl, rfl⟩

lemma kk (m u) : Q.mul (Q.K m) (Q.K u) = Q.mul (Q.K u) (Q.K m) := by
  rw [Q.K_add, Q.K_add]
  exact congrArg Q.K (add_comm m u)
end

def c (i : Fin n) : Cochar (n + 1) := Pi.single i.castSucc 1 - Pi.single i.succ 1

def g (n) (h : ∀ i : Fin n, cPair (c i) (c i) = 2) (k : ∀ i j : Fin n, i ≠ j → cPair (c i) (c j) ≤ 0) : RootDatum (n + 1) n :=
  ⟨c, c, fun _ => 1, by simp, h, k, by simp [cPair, mul_comm]⟩

lemma gap (hv : v ≠ 0) (hh : v * v ≠ 1) : v - v⁻¹ ≠ 0 := fun h => hh (by grind)

lemma center {h k} (P : ReductiveQGAlg (g 1 h k) v A) (hv : v ≠ 0) (hh : v * v ≠ 1) : CommutesWithAllGens P (gl2Casimir P) := by
  let : Add A := ⟨P.add⟩
  let : Mul A := ⟨P.mul⟩
  let : Neg A := ⟨P.neg⟩
  let : Zero A := ⟨P.zero⟩
  let : One A := ⟨P.one⟩
  let : Ring A := .ofMinimalAxioms P.add_assoc P.zero_add (fun x => (P.add_comm _ _).trans (P.add_neg x)) P.mul_assoc P.one_mul P.mul_one P.left_distrib P.right_distrib
  let : SMul ℚ A := ⟨P.smul⟩
  let : Module ℚ A := .ofMinimalAxioms P.smul_add P.add_smul (fun a b x => (P.smul_smul a b x).symm) P.one_smul
  let : IsScalarTower ℚ A A := ⟨P.smul_mul_left⟩
  let : SMulCommClass ℚ A A := ⟨fun a x y => (P.smul_mul_right a x y).symm⟩
  let m := ssCoroot (g 1 h k) 0
  have em u : P.K u * P.E 0 = v ^ cPair u (c 0) • (P.E 0 * P.K u) := zp v _ ▸ (move P (P.K_E_conj u 0)).1
  have fm u : P.K u * P.F 0 = v ^ (-cPair u (c 0)) • (P.F 0 * P.K u) := zp v _ ▸ (move P (P.K_F_conj u 0)).1
  have hd := gap hv hh
  have h : P.E 0 * P.F 0 + -(P.F 0 * P.E 0) = (v ^ (1 : ℤ) - v ^ (-1 : ℤ))⁻¹ • (P.K m + -P.K (cNeg m)) := by
    rw [← zp, ← zp]
    exact P.E_F_comm 0 0
  rw [← sub_eq_add_neg, sub_eq_iff_eq_add] at h
  have a : cPair m (c 0) = 2 := rfl
  have b : cPair (cNeg m) (c 0) = -2 := rfl
  have q (u w) : P.K u * P.K w = P.K w * P.K u := kk P _ _
  suffices ∀ C, C = P.F 0 * P.E 0 + ((v - v⁻¹) * (v - v⁻¹))⁻¹ • (v • P.K m + v⁻¹ • P.K (cNeg m)) →
      (∀ u, C * P.K u = P.K u * C) ∧ C * P.E 0 = P.E 0 * C ∧ C * P.F 0 = P.F 0 * C from
    let ⟨a, b, c⟩ := this _ rfl; ⟨a, Fin.forall_fin_one.2 b, Fin.forall_fin_one.2 c⟩
  rintro _ rfl
  refine ⟨fun u => ?_, ?_, ?_⟩ <;> simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  · rw [← mul_assoc (P.K u), fm, smul_mul_assoc, mul_assoc _ (P.K u), em, mul_smul_comm, smul_smul, ← zpow_add₀ hv]
    simp [q u, mul_assoc]
  simp only [← mul_assoc, h, em, a, b, add_mul, smul_mul_assoc, neg_mul]
  on_goal 2 => simp only [mul_assoc, h, fm, a, b, mul_add, mul_smul_comm, mul_neg]
  all_goals match_scalars <;> norm_num <;> field_simp <;> ring

abbrev M (r : ℕ) := Matrix (Fin r) (Fin r) ℚ

def dg (v : ℚ) (u : Cochar r) : M r := diagonal fun i => v ^ u i

lemma root (u) (i : Fin n) : cPair u (c i) = u i.castSucc - u i.succ := by
  rw [cPair, fold]
  exact (dotProduct_sub ..).trans (by simp)

lemma conjM (hv : v ≠ 0) (u : Cochar r) (a b : Fin r) :
    dg v u * single a b 1 * dg v (cNeg u) = v ^ (u a - u b) • single a b 1 := by
  ext i j
  simp [dg, single_apply, cNeg]
  split_ifs with h
  · simp [← h.1, ← h.2, zpow_sub₀ hv, div_eq_mul_inv]
  · rfl

def model {h k} (hv : v ≠ 0) (hh : v * v ≠ 1) : ReductiveQGAlg (g n h k) v (M (n + 1)) :=
  ⟨0, 1, (· + ·), (-·), (· * ·), (· • ·), add_assoc, add_comm, zero_add, add_neg_cancel, mul_assoc, one_mul, mul_one, mul_add, add_mul,
    smul_zero, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, add_smul, one_smul ℚ, dg v, fun i => single i.castSucc i.succ 1,
    fun i => single i.succ i.castSucc 1, by simp [dg, cZero], by simp [dg, cAdd, zpow_add₀ hv],
    fun u i => by rw [zp]; exact root u i ▸ conjM hv u _ _,
    fun u i => by rw [zp]; exact root u i ▸ neg_sub (u i.castSucc) _ ▸ conjM hv u _ _, fun i j => by
      have hd := gap hv hh
      split_ifs with h
      · subst h
        have ne := i.castSucc_lt_succ.ne
        ext a b
        simp [dg, zp, g, ssCoroot, cSmul, cNeg, c, single_apply, diagonal_apply, Pi.single_apply]
        split_ifs <;> simp_all <;> grind
      · simp [single_mul_single_of_ne, h, Ne.symm h]⟩

lemma mm : (fun x y : M r => x * y) = @matMul r := by
  funext
  exact (fold _).symm

theorem OMA.solution : type_of% @OMA.S_mo_449132.main := by
  refine ⟨fun r n D v A Q hv => ⟨fun u hu => ⟨kk Q u, fun i => ?_, fun i => ?_⟩, fun i j => pair i j ▸ ⟨Q.K_E_conj _ _, Q.K_F_conj _ _⟩⟩,
    fun r n D v A Q hv => ⟨invK Q, fun i => ⟨by rw [Q.mul_one, Q.add_comm, Q.add_neg], by rw [Q.one_mul, Q.add_neg]⟩, fun i j =>
      ⟨pair i j ▸ (move Q (Q.K_F_conj _ _)).1, pair j i ▸ (move Q (Q.K_E_conj _ _)).2, ?_⟩⟩,
    ⟨g 1 (by decide) (by decide), by decide, by decide, rfl, by unfold IsCentralCochar; decide, fun _ _ => center, fun v hv hh =>
      ⟨model hv hh, mm, fun u => ?_, fun u => ?_, ?_, ?_, ?_⟩⟩,
    g 2 (by decide) (by decide), by decide, by decide, rfl, rfl, by unfold IsCentralCochar; decide, fun v hv hh =>
      ⟨model hv hh, mm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa [hu i, zp, Q.one_smul] using (move Q (Q.K_E_conj u i)).1
  · simpa [hu i, zp, Q.one_smul] using (move Q (Q.K_F_conj u i)).1
  · simpa [zp, cartanEntry, D.symm i j] using inv_mul_cancel₀ (zpow_ne_zero _ hv)
  all_goals simp [model, dg, zp, vec2, vec3, qSerreExpr] <;> grind
