import OMAReductions.R_mo_62654_R1
import Mathlib

/-!
# Existence of a stable graded real Clifford representation on `ℓ²(ℕ, ℝ)` (`mo-62654.R1.H1`)

For every `m : ℤ`, we construct a graded real `⋆`-representation `a : Action m H` on
`H = ℓ²(ℕ, ℝ)` as the countably infinite orthogonal direct sum of the regular graded real
Clifford representation indexed by `Idx m.natAbs := Bool × (Fin m.natAbs → Bool)`.

For any finite-dimensional graded representation `b : Action m (EuclideanSpace ℝ (Fin k))`,
the matrix-coefficient map
`Ψ v (q, x) = (Fintype.card (Idx m.natAbs) : ℝ)^(-1/2) * (star (wordOp b x) v) q`
(supported on `q < k`) is an explicit equivariant linear isometry into `H`, proving `Stable a`.
-/

namespace OMA.P_mo_62654_R1_H1

open OMA.S_mo_62654
open scoped lp InnerProductSpace ENNReal

/-! ### 1. Signs, index type, and bit-flips -/

private def eps (m : ℤ) : ℝ :=
  if 0 ≤ m then 1 else -1

private lemma eps_sq (m : ℤ) : eps m * eps m = 1 := by
  unfold eps
  split_ifs <;> norm_num

private lemma eps_cases (m : ℤ) : eps m = 1 ∨ eps m = -1 := by
  unfold eps
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma abs_eps (m : ℤ) : |eps m| = 1 := by
  rcases eps_cases m with h | h <;> simp [h]

private abbrev Idx (d : ℕ) := Bool × (Fin d → Bool)

private def flipBit {d : ℕ} (i : Fin d) (S : Fin d → Bool) : Fin d → Bool :=
  Function.update S i (!S i)

private lemma flipBit_apply_self {d : ℕ} (i : Fin d) (S : Fin d → Bool) :
    flipBit i S i = !S i := by
  simp [flipBit]

private lemma flipBit_apply_ne {d : ℕ} {i j : Fin d} (h : j ≠ i) (S : Fin d → Bool) :
    flipBit i S j = S j := by
  simp [flipBit, h]

private lemma flipBit_involutive {d : ℕ} (i : Fin d) : Function.Involutive (flipBit i) := by
  intro S
  funext j
  by_cases h : j = i
  · subst h
    simp [flipBit]
  · simp [flipBit, h]

private lemma flipBit_comm {d : ℕ} {i j : Fin d} (hij : i ≠ j) (S : Fin d → Bool) :
    flipBit i (flipBit j S) = flipBit j (flipBit i S) := by
  funext k
  by_cases hki : k = i
  · subst hki
    simp [flipBit, hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [flipBit, hki]
    · simp [flipBit, hki, hkj]

private def countBelow {d : ℕ} (i : Fin d) (S : Fin d → Bool) : ℕ :=
  ((List.finRange d).filter fun j => decide (j < i) && S j).length

private def genSign (m : ℤ) (i : Fin m.natAbs) (x : Idx m.natAbs) : ℝ :=
  (if x.1 then (-1 : ℝ) else 1) *
    ((-1 : ℝ) ^ countBelow i x.2) *
    (if x.2 i then eps m else 1)

private lemma genSign_cases (m : ℤ) (i : Fin m.natAbs) (x : Idx m.natAbs) :
    genSign m i x = 1 ∨ genSign m i x = -1 := by
  unfold genSign
  have h1 : (if x.1 then (-1 : ℝ) else 1) = 1 ∨ (if x.1 then (-1 : ℝ) else 1) = -1 := by
    cases x.1 <;> simp
  have h2 : (-1 : ℝ) ^ countBelow i x.2 = 1 ∨ (-1 : ℝ) ^ countBelow i x.2 = -1 :=
    neg_one_pow_eq_or ℝ (countBelow i x.2)
  have h3 : (if x.2 i then eps m else 1) = 1 ∨ (if x.2 i then eps m else 1) = -1 := by
    cases x.2 i
    · simp
    · simpa using eps_cases m
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    simp [h1, h2, h3]

private lemma genSign_sq (m : ℤ) (i : Fin m.natAbs) (x : Idx m.natAbs) :
    genSign m i x * genSign m i x = 1 := by
  rcases genSign_cases m i x with h | h <;> simp [h]

private lemma genSign_not_grade (m : ℤ) (i : Fin m.natAbs) (g : Bool) (S : Fin m.natAbs → Bool) :
    genSign m i (!g, S) = -genSign m i (g, S) := by
  unfold genSign
  cases g <;> by_cases hSi : S i = true <;> simp [hSi]

private lemma countBelow_flipBit_self {d : ℕ} (i : Fin d) (S : Fin d → Bool) :
    countBelow i (flipBit i S) = countBelow i S := by
  unfold countBelow
  congr 1
  apply List.filter_congr
  intro j _
  by_cases h : j = i
  · subst h
    simp
  · simp [flipBit_apply_ne h]

private lemma countBelow_flipBit_gt {d : ℕ} {i j : Fin d} (hij : i < j) (S : Fin d → Bool) :
    countBelow i (flipBit j S) = countBelow i S := by
  unfold countBelow
  congr 1
  apply List.filter_congr
  intro k _
  by_cases hkj : k = j
  · have hnot : ¬ (k < i) := by rw [hkj]; exact not_lt_of_gt hij
    simp [hnot]
  · simp [flipBit_apply_ne hkj]

private lemma neg_one_pow_countBelow_flipBit_lt {d : ℕ} {i j : Fin d} (hij : i < j)
    (S : Fin d → Bool) :
    (-1 : ℝ) ^ countBelow j (flipBit i S) = -((-1 : ℝ) ^ countBelow j S) := by
  have hlen : ∀ (L : List (Fin d)), L.Nodup → i ∈ L →
      ((-1 : ℝ) ^ (L.filter fun k => decide (k < j) && flipBit i S k).length) =
        -((-1 : ℝ) ^ (L.filter fun k => decide (k < j) && S k).length) := by
    intro L hnd hi
    induction L with
    | nil => simp at hi
    | cons a L' ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hi with rfl | hi'
      · have hrest : L'.filter (fun k => decide (k < j) && flipBit i S k) =
            L'.filter (fun k => decide (k < j) && S k) := by
          apply List.filter_congr
          intro k hk
          have hki : k ≠ i := fun h => hnd.1 (h ▸ hk)
          simp [flipBit_apply_ne hki]
        simp only [List.filter_cons, decide_eq_true hij, Bool.true_and, flipBit_apply_self, hrest]
        by_cases hSi : S i = true
        · simp [hSi, pow_succ]
        · have hSf : S i = false := Bool.eq_false_iff.mpr hSi
          simp [hSf, pow_succ]
      · have hai : a ≠ i := fun h => hnd.1 (h ▸ hi')
        simp only [List.filter_cons, flipBit_apply_ne hai]
        cases hcond : (decide (a < j) && S a)
        · simp [ih hnd.2 hi']
        · simp [pow_succ, ih hnd.2 hi']
  exact hlen (List.finRange d) (List.nodup_finRange d) (List.mem_finRange i)

private lemma genSign_flipBit_self (m : ℤ) (i : Fin m.natAbs) (g : Bool) (S : Fin m.natAbs → Bool) :
    genSign m i (g, flipBit i S) = eps m * genSign m i (g, S) := by
  simp only [genSign, countBelow_flipBit_self, flipBit_apply_self]
  by_cases hSi : S i = true
  · simp only [hSi, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one]
    have he := eps_sq m
    calc
      (if g then (-1 : ℝ) else 1) * (-1) ^ countBelow i S
          = (if g then (-1 : ℝ) else 1) * (-1) ^ countBelow i S * (eps m * eps m) := by
            rw [he, mul_one]
      _ = eps m * ((if g then (-1 : ℝ) else 1) * (-1) ^ countBelow i S * eps m) := by ring
  · have hSf : S i = false := Bool.eq_false_iff.mpr hSi
    simp only [hSf, Bool.not_false, Bool.false_eq_true, ↓reduceIte, mul_one]
    ring

private lemma genSign_anticomm (m : ℤ) {i j : Fin m.natAbs} (hij : i ≠ j)
    (g : Bool) (S : Fin m.natAbs → Bool) :
    genSign m i (g, S) * genSign m j (g, flipBit i S) =
      -(genSign m j (g, S) * genSign m i (g, flipBit j S)) := by
  simp only [genSign, flipBit_apply_ne hij.symm, flipBit_apply_ne hij]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [countBelow_flipBit_gt hlt, neg_one_pow_countBelow_flipBit_lt hlt]
    ring
  · rw [countBelow_flipBit_gt hgt, neg_one_pow_countBelow_flipBit_lt hgt]
    ring

/-! ### 2. Signed-permutation operators on `H = ℓ²(ℕ, ℝ)` -/

private lemma memℓp_signedPerm (σ : ℕ → ℕ) (hσ : Function.Involutive σ)
    (sgn : ℕ → ℝ) (hsgn : ∀ n, sgn n = 1 ∨ sgn n = -1) (v : H) :
    Memℓp (fun n => sgn n * v (σ n)) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  have hv := (memℓp_gen_iff h2).mp (lp.memℓp v)
  have heq : (fun n => ‖sgn n * v (σ n)‖ ^ (2 : ℝ≥0∞).toReal) =
      (fun n => ‖v (σ n)‖ ^ (2 : ℝ≥0∞).toReal) := by
    funext n
    rcases hsgn n with h | h <;> simp [h]
  rw [heq]
  exact hv.comp_injective hσ.injective

private noncomputable def signedPermLI (σ : ℕ → ℕ) (hσ : Function.Involutive σ)
    (sgn : ℕ → ℝ) (hsgn : ∀ n, sgn n = 1 ∨ sgn n = -1) : H →ₗᵢ[ℝ] H where
  toFun v := ⟨fun n => sgn n * v (σ n), memℓp_signedPerm σ hσ sgn hsgn v⟩
  map_add' v w := by
    ext n
    change sgn n * (v (σ n) + w (σ n)) = sgn n * v (σ n) + sgn n * w (σ n)
    ring
  map_smul' c v := by
    ext n
    change sgn n * (c * v (σ n)) = c * (sgn n * v (σ n))
    ring
  norm_map' v := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hsq :
        ‖(⟨fun n => sgn n * v (σ n), memℓp_signedPerm σ hσ sgn hsgn v⟩ : H)‖ ^ (2 : ℝ≥0∞).toReal =
          ‖v‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
      have hterm : ∀ n, ‖sgn n * v (σ n)‖ ^ (2 : ℝ≥0∞).toReal = ‖v (σ n)‖ ^ (2 : ℝ≥0∞).toReal := by
        intro n
        rcases hsgn n with h | h <;> simp [h]
      simp_rw [hterm]
      exact Equiv.tsum_eq hσ.toPerm (fun n => ‖v n‖ ^ (2 : ℝ≥0∞).toReal)
    exact Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) hsq

private noncomputable def signedPermOp (σ : ℕ → ℕ) (hσ : Function.Involutive σ)
    (sgn : ℕ → ℝ) (hsgn : ∀ n, sgn n = 1 ∨ sgn n = -1) : Op :=
  (signedPermLI σ hσ sgn hsgn).toContinuousLinearMap

private lemma signedPermOp_apply (σ : ℕ → ℕ) (hσ : Function.Involutive σ)
    (sgn : ℕ → ℝ) (hsgn : ∀ n, sgn n = 1 ∨ sgn n = -1) (v : H) (n : ℕ) :
    signedPermOp σ hσ sgn hsgn v n = sgn n * v (σ n) :=
  rfl

private lemma signedPermOp_mul_apply (σ₁ : ℕ → ℕ) (hσ₁ : Function.Involutive σ₁)
    (sgn₁ : ℕ → ℝ) (hsgn₁ : ∀ n, sgn₁ n = 1 ∨ sgn₁ n = -1)
    (σ₂ : ℕ → ℕ) (hσ₂ : Function.Involutive σ₂)
    (sgn₂ : ℕ → ℝ) (hsgn₂ : ∀ n, sgn₂ n = 1 ∨ sgn₂ n = -1) (v : H) (n : ℕ) :
    (signedPermOp σ₁ hσ₁ sgn₁ hsgn₁ * signedPermOp σ₂ hσ₂ sgn₂ hsgn₂) v n =
      sgn₁ n * (sgn₂ (σ₁ n) * v (σ₂ (σ₁ n))) :=
  rfl

private lemma star_signedPermOp (σ : ℕ → ℕ) (hσ : Function.Involutive σ)
    (sgn : ℕ → ℝ) (hsgn : ∀ n, sgn n = 1 ∨ sgn n = -1) :
    star (signedPermOp σ hσ sgn hsgn) = signedPermOp σ hσ (fun n => sgn (σ n)) (fun n => hsgn (σ n)) := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  change (∑' n : ℕ, ⟪sgn n * v (σ n), w n⟫_ℝ) = ∑' n : ℕ, ⟪v n, sgn (σ n) * w (σ n)⟫_ℝ
  rw [← Equiv.tsum_eq hσ.toPerm (fun n => ⟪sgn n * v (σ n), w n⟫_ℝ)]
  congr 1
  funext n
  simp only [Function.Involutive.coe_toPerm, hσ n, RCLike.inner_apply, conj_trivial]
  ring

/-! ### 3. Construction of the regular graded representation on `H = ℓ²(ℕ, ℝ)` -/

private def natProdFinEquiv (N : ℕ) (hN : 0 < N) : ℕ × Fin N ≃ ℕ where
  toFun p := N * p.1 + p.2.1
  invFun n := (n / N, ⟨n % N, Nat.mod_lt n hN⟩)
  left_inv p := by
    ext
    · dsimp
      rw [Nat.mul_add_div hN, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv n := by
    dsimp
    exact Nat.div_add_mod n N

private noncomputable def idxEquiv (d : ℕ) : ℕ ≃ ℕ × Idx d :=
  (natProdFinEquiv (Fintype.card (Idx d)) Fintype.card_pos).symm.trans
    (Equiv.prodCongr (Equiv.refl ℕ) (Fintype.equivFin (Idx d)).symm)

private noncomputable def gradePerm (d : ℕ) (n : ℕ) : ℕ :=
  (idxEquiv d).symm ((idxEquiv d n).1, (!(idxEquiv d n).2.1, (idxEquiv d n).2.2))

private lemma gradePerm_involutive (d : ℕ) : Function.Involutive (gradePerm d) := by
  intro n
  simp [gradePerm]

private noncomputable def genPerm (d : ℕ) (i : Fin d) (n : ℕ) : ℕ :=
  (idxEquiv d).symm ((idxEquiv d n).1, ((idxEquiv d n).2.1, flipBit i (idxEquiv d n).2.2))

private lemma genPerm_involutive (d : ℕ) (i : Fin d) : Function.Involutive (genPerm d i) := by
  intro n
  simp only [genPerm, Equiv.apply_symm_apply]
  rw [flipBit_involutive i]
  simp

private noncomputable def regSgn (m : ℤ) (i : Fin m.natAbs) (n : ℕ) : ℝ :=
  eps m * genSign m i (idxEquiv m.natAbs n).2

private lemma regSgn_cases (m : ℤ) (i : Fin m.natAbs) (n : ℕ) :
    regSgn m i n = 1 ∨ regSgn m i n = -1 := by
  unfold regSgn
  rcases eps_cases m with h1 | h1 <;> rcases genSign_cases m i (idxEquiv m.natAbs n).2 with h2 | h2 <;>
    simp [h1, h2]

private noncomputable def regAction (m : ℤ) : Action m H where
  grade := signedPermOp (gradePerm m.natAbs) (gradePerm_involutive m.natAbs)
    (fun _ => 1) (fun _ => Or.inl rfl)
  gen i := signedPermOp (genPerm m.natAbs i) (genPerm_involutive m.natAbs i)
    (regSgn m i) (regSgn_cases m i)
  grade_star := by
    rw [star_signedPermOp]
  grade_sq := by
    apply ContinuousLinearMap.ext
    intro v
    ext n
    rw [signedPermOp_mul_apply]
    simp only [one_mul, gradePerm_involutive m.natAbs n]
    rfl
  odd i := by
    apply ContinuousLinearMap.ext
    intro v
    ext n
    rw [signedPermOp_mul_apply]
    simp only [neg_apply, lp.coeFn_neg, Pi.neg_apply, signedPermOp_mul_apply, one_mul, regSgn,
      gradePerm, genPerm, Equiv.apply_symm_apply]
    rw [genSign_not_grade]
    ring
  gen_star i := by
    rw [star_signedPermOp]
    apply ContinuousLinearMap.ext
    intro v
    ext n
    have hsplit : (if 0 ≤ m then
        signedPermOp (genPerm m.natAbs i) (genPerm_involutive m.natAbs i)
          (regSgn m i) (regSgn_cases m i)
      else
        -(signedPermOp (genPerm m.natAbs i) (genPerm_involutive m.natAbs i)
          (regSgn m i) (regSgn_cases m i))) v n =
      eps m * (signedPermOp (genPerm m.natAbs i) (genPerm_involutive m.natAbs i)
        (regSgn m i) (regSgn_cases m i) v n) := by
      unfold eps
      split_ifs <;> simp
    rw [hsplit]
    simp only [signedPermOp_apply, regSgn, genPerm, Equiv.apply_symm_apply]
    rw [genSign_flipBit_self]
    ring
  gen_sq i := by
    apply ContinuousLinearMap.ext
    intro v
    ext n
    have hsplit : (if 0 ≤ m then (1 : Op) else -1) v n = eps m * v n := by
      unfold eps
      split_ifs <;> simp
    rw [hsplit, signedPermOp_mul_apply]
    simp only [regSgn, genPerm, Equiv.apply_symm_apply]
    rw [genSign_flipBit_self, flipBit_involutive i]
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]
    have he := eps_sq m
    have hg := genSign_sq m i (idxEquiv m.natAbs n).2
    calc
      eps m * genSign m i (idxEquiv m.natAbs n).2 *
          (eps m * (eps m * genSign m i (idxEquiv m.natAbs n).2) * v n)
          = (eps m * eps m) * (genSign m i (idxEquiv m.natAbs n).2 *
              genSign m i (idxEquiv m.natAbs n).2) * eps m * v n := by ring
      _ = eps m * v n := by rw [he, hg]; ring
  anticommute i j hij := by
    apply ContinuousLinearMap.ext
    intro v
    ext n
    rw [signedPermOp_mul_apply]
    simp only [neg_apply, lp.coeFn_neg, Pi.neg_apply, signedPermOp_mul_apply, regSgn, genPerm,
      Equiv.apply_symm_apply]
    rw [flipBit_comm hij]
    have hanti := genSign_anticomm m hij (idxEquiv m.natAbs n).2.1 (idxEquiv m.natAbs n).2.2
    calc
      eps m * genSign m i (idxEquiv m.natAbs n).2 *
          (eps m * genSign m j ((idxEquiv m.natAbs n).2.1, flipBit i (idxEquiv m.natAbs n).2.2) *
            v ((idxEquiv m.natAbs).symm
              ((idxEquiv m.natAbs n).1,
                ((idxEquiv m.natAbs n).2.1, flipBit j (flipBit i (idxEquiv m.natAbs n).2.2)))))
          = eps m * eps m *
              (genSign m i ((idxEquiv m.natAbs n).2.1, (idxEquiv m.natAbs n).2.2) *
                genSign m j ((idxEquiv m.natAbs n).2.1, flipBit i (idxEquiv m.natAbs n).2.2)) *
              v ((idxEquiv m.natAbs).symm
                ((idxEquiv m.natAbs n).1,
                  ((idxEquiv m.natAbs n).2.1, flipBit j (flipBit i (idxEquiv m.natAbs n).2.2)))) := by
            ring
      _ = -(eps m * genSign m j (idxEquiv m.natAbs n).2 *
            (eps m * genSign m i ((idxEquiv m.natAbs n).2.1, flipBit j (idxEquiv m.natAbs n).2.2) *
              v ((idxEquiv m.natAbs).symm
                ((idxEquiv m.natAbs n).1,
                  ((idxEquiv m.natAbs n).2.1, flipBit j (flipBit i (idxEquiv m.natAbs n).2.2)))))) := by
            rw [hanti]
            ring

/-! ### 4. Word operators for any finite-dimensional `Action m V` -/

private lemma gen_star_eq_eps {m : ℤ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (b : Action m V) (i : Fin m.natAbs) :
    star (b.gen i) = eps m • b.gen i := by
  rw [b.gen_star i]
  unfold eps
  split_ifs <;> simp

private lemma gen_sq_eq_eps {m : ℤ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (b : Action m V) (i : Fin m.natAbs) :
    b.gen i * b.gen i = eps m • (1 : V →L[ℝ] V) := by
  rw [b.gen_sq i]
  unfold eps
  split_ifs <;> simp

private lemma gen_mul_grade {m : ℤ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (b : Action m V) (i : Fin m.natAbs) :
    b.gen i * b.grade = -(b.grade * b.gen i) := by
  rw [b.odd i, neg_neg]

private noncomputable def prodList {m : ℤ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (b : Action m V) (S : Fin m.natAbs → Bool) :
    List (Fin m.natAbs) → (V →L[ℝ] V)
  | [] => 1
  | j :: L => (if S j then b.gen j else 1) * prodList b S L

private noncomputable def wordOp {m : ℤ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (b : Action m V) (x : Idx m.natAbs) :
    V →L[ℝ] V :=
  (if x.1 then b.grade else 1) * prodList b x.2 (List.finRange m.natAbs)

private lemma prodList_flipBit_of_not_mem {m : ℤ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (b : Action m V) (i : Fin m.natAbs)
    (S : Fin m.natAbs → Bool) :
    ∀ L : List (Fin m.natAbs), i ∉ L → prodList b (flipBit i S) L = prodList b S L
  | [], _ => rfl
  | j :: L, hnot => by
    have hji : j ≠ i := fun h => hnot (by simp [h])
    have hiL : i ∉ L := fun h => hnot (by simp [h])
    simp [prodList, flipBit_apply_ne hji, prodList_flipBit_of_not_mem b i S L hiL]

private lemma gen_mul_prodList {m : ℤ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (b : Action m V) (i : Fin m.natAbs)
    (S : Fin m.natAbs → Bool) :
    ∀ L : List (Fin m.natAbs), L.Pairwise (· < ·) → i ∈ L →
      b.gen i * prodList b S L =
        (((-1 : ℝ) ^ (L.filter fun j => decide (j < i) && S j).length) *
          (if S i then eps m else 1)) • prodList b (flipBit i S) L
  | [], _, hi => by simp at hi
  | j :: L, hp, hi => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hi with rfl | hiL
    · have hi_not : i ∉ L := fun h => lt_irrefl i (hp.1 i h)
      have hfilt : (i :: L).filter (fun k => decide (k < i) && S k) = [] := by
        rw [List.filter_eq_nil_iff]
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hkL
        · simp
        · have hnot : ¬ (k < i) := not_lt_of_gt (hp.1 k hkL)
          simp [hnot]
      rw [hfilt, List.length_nil, pow_zero, one_mul]
      simp only [prodList, flipBit_apply_self, prodList_flipBit_of_not_mem b i S L hi_not]
      cases hSi : S i
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, one_mul, ← mul_assoc,
          gen_sq_eq_eps, smul_mul_assoc, one_mul]
    · have hji : j < i := hp.1 i hiL
      have hjne : j ≠ i := ne_of_lt hji
      have ih := gen_mul_prodList b i S L hp.2 hiL
      simp only [prodList, flipBit_apply_ne hjne, List.filter_cons, decide_eq_true hji,
        Bool.true_and]
      cases hSj : S j
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, ih]
      · simp only [↓reduceIte, List.length_cons, pow_succ]
        calc
          b.gen i * (b.gen j * prodList b S L)
              = (b.gen i * b.gen j) * prodList b S L := (mul_assoc _ _ _).symm
          _ = -(b.gen j * b.gen i) * prodList b S L := by rw [b.anticommute i j hjne.symm]
          _ = -(b.gen j * (b.gen i * prodList b S L)) := by rw [neg_mul, mul_assoc]
          _ = -(b.gen j * ((((-1 : ℝ) ^ (L.filter fun k => decide (k < i) && S k).length) *
                (if S i then eps m else 1)) • prodList b (flipBit i S) L)) := by rw [ih]
          _ = (((-1 : ℝ) ^ (L.filter fun k => decide (k < i) && S k).length * (-1)) *
                (if S i then eps m else 1)) • (b.gen j * prodList b (flipBit i S) L) := by
              rw [mul_smul_comm, ← neg_smul]
              congr 1
              ring

private lemma grade_mul_wordOp {m : ℤ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (b : Action m V) (g : Bool)
    (S : Fin m.natAbs → Bool) :
    b.grade * wordOp b (g, S) = wordOp b (!g, S) := by
  unfold wordOp
  cases g
  · simp
  · simp [← mul_assoc, b.grade_sq]

private lemma gen_mul_wordOp {m : ℤ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (b : Action m V) (i : Fin m.natAbs)
    (g : Bool) (S : Fin m.natAbs → Bool) :
    b.gen i * wordOp b (g, S) = genSign m i (g, S) • wordOp b (g, flipBit i S) := by
  have hprod := gen_mul_prodList b i S (List.finRange m.natAbs)
    (List.pairwise_lt_finRange m.natAbs) (List.mem_finRange i)
  unfold wordOp genSign countBelow
  cases g
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, hprod]
  · simp only [↓reduceIte]
    calc
      b.gen i * (b.grade * prodList b S (List.finRange m.natAbs))
          = (b.gen i * b.grade) * prodList b S (List.finRange m.natAbs) := (mul_assoc _ _ _).symm
      _ = -(b.grade * b.gen i) * prodList b S (List.finRange m.natAbs) := by rw [gen_mul_grade]
      _ = -(b.grade * (b.gen i * prodList b S (List.finRange m.natAbs))) := by
          rw [neg_mul, mul_assoc]
      _ = -(b.grade * ((((-1 : ℝ) ^
            ((List.finRange m.natAbs).filter fun j => decide (j < i) && S j).length) *
            (if S i then eps m else 1)) • prodList b (flipBit i S) (List.finRange m.natAbs))) := by
          rw [hprod]
      _ = ((-1 : ℝ) *
            ((-1 : ℝ) ^ ((List.finRange m.natAbs).filter fun j => decide (j < i) && S j).length) *
            (if S i then eps m else 1)) •
          (b.grade * prodList b (flipBit i S) (List.finRange m.natAbs)) := by
          rw [mul_smul_comm, ← neg_smul]
          congr 1
          ring

private lemma star_wordOp_mul_grade {m : ℤ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (b : Action m V) (g : Bool)
    (S : Fin m.natAbs → Bool) :
    star (wordOp b (g, S)) * b.grade = star (wordOp b (!g, S)) := by
  have h := congrArg star (grade_mul_wordOp b g S)
  rw [star_mul, b.grade_star] at h
  exact h

private lemma star_wordOp_mul_gen {m : ℤ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (b : Action m V) (i : Fin m.natAbs)
    (g : Bool) (S : Fin m.natAbs → Bool) :
    star (wordOp b (g, S)) * b.gen i =
      (eps m * genSign m i (g, S)) • star (wordOp b (g, flipBit i S)) := by
  have h := congrArg star (gen_mul_wordOp b i g S)
  rw [star_mul, gen_star_eq_eps, star_smul, star_trivial (genSign m i (g, S)), mul_smul_comm] at h
  have h2 := congrArg (fun T : V →L[ℝ] V => eps m • T) h
  rw [smul_smul, eps_sq, one_smul, smul_smul] at h2
  exact h2

private lemma prodList_unitary {m : ℤ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (b : Action m V) (S : Fin m.natAbs → Bool) :
    ∀ L : List (Fin m.natAbs), prodList b S L * star (prodList b S L) = 1
  | [] => by simp [prodList]
  | j :: L => by
    simp only [prodList, star_mul]
    have ih := prodList_unitary b S L
    calc
      (if S j then b.gen j else 1) * prodList b S L *
          (star (prodList b S L) * star (if S j then b.gen j else 1))
          = (if S j then b.gen j else 1) * (prodList b S L * star (prodList b S L)) *
              star (if S j then b.gen j else 1) := by simp only [mul_assoc]
      _ = (if S j then b.gen j else 1) * star (if S j then b.gen j else 1) := by rw [ih, mul_one]
      _ = 1 := by
          cases S j
          · simp
          · simp only [↓reduceIte, gen_star_eq_eps, mul_smul_comm, gen_sq_eq_eps, smul_smul,
              eps_sq, one_smul]

private lemma wordOp_mul_star {m : ℤ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (b : Action m V) (x : Idx m.natAbs) :
    wordOp b x * star (wordOp b x) = 1 := by
  unfold wordOp
  rw [star_mul]
  calc
    (if x.1 then b.grade else 1) * prodList b x.2 (List.finRange m.natAbs) *
        (star (prodList b x.2 (List.finRange m.natAbs)) * star (if x.1 then b.grade else 1))
        = (if x.1 then b.grade else 1) *
            (prodList b x.2 (List.finRange m.natAbs) *
              star (prodList b x.2 (List.finRange m.natAbs))) *
            star (if x.1 then b.grade else 1) := by simp only [mul_assoc]
    _ = (if x.1 then b.grade else 1) * star (if x.1 then b.grade else 1) := by
        rw [prodList_unitary, mul_one]
    _ = 1 := by
        cases x.1
        · simp
        · simp [b.grade_star, b.grade_sq]

private lemma norm_star_wordOp {m : ℤ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (b : Action m V) (x : Idx m.natAbs) (v : V) :
    ‖star (wordOp b x) v‖ = ‖v‖ := by
  have hinner : ⟪star (wordOp b x) v, star (wordOp b x) v⟫_ℝ = ⟪v, v⟫_ℝ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    change ⟪(wordOp b x * star (wordOp b x)) v, v⟫_ℝ = ⟪v, v⟫_ℝ
    rw [wordOp_mul_star]
    rfl
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hinner

/-! ### 5. Stability via finitely-supported matrix-coefficient embedding -/

private noncomputable def embedFun {m : ℤ} {k : ℕ}
    (b : Action m (EuclideanSpace ℝ (Fin k))) (v : EuclideanSpace ℝ (Fin k)) (n : ℕ) : ℝ :=
  if hq : (idxEquiv m.natAbs n).1 < k then
    (Real.sqrt (Fintype.card (Idx m.natAbs)))⁻¹ *
      (star (wordOp b (idxEquiv m.natAbs n).2) v) ⟨(idxEquiv m.natAbs n).1, hq⟩
  else
    0

private lemma embedFun_memℓp {m : ℤ} {k : ℕ}
    (b : Action m (EuclideanSpace ℝ (Fin k))) (v : EuclideanSpace ℝ (Fin k)) :
    Memℓp (embedFun b v) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  let S : Finset ℕ := (Finset.range k ×ˢ (Finset.univ : Finset (Idx m.natAbs))).image
    (idxEquiv m.natAbs).symm
  refine summable_of_ne_finset_zero (s := S) fun n hn => ?_
  have hge : ¬ (idxEquiv m.natAbs n).1 < k := by
    intro hlt
    apply hn
    refine Finset.mem_image.mpr ⟨idxEquiv m.natAbs n, ?_, (idxEquiv m.natAbs).symm_apply_apply n⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt, Finset.mem_univ _⟩
  simp [embedFun, hge]

private noncomputable def embedLI {m : ℤ} {k : ℕ}
    (b : Action m (EuclideanSpace ℝ (Fin k))) : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] H where
  toFun v := ⟨embedFun b v, embedFun_memℓp b v⟩
  map_add' v w := by
    ext n
    change embedFun b (v + w) n = embedFun b v n + embedFun b w n
    unfold embedFun
    split_ifs with hq
    · simp only [map_add, PiLp.add_apply]
      ring
    · simp
  map_smul' c v := by
    ext n
    change embedFun b (c • v) n = c * embedFun b v n
    unfold embedFun
    split_ifs with hq
    · simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
      ring
    · simp
  norm_map' v := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hsq : ‖(⟨embedFun b v, embedFun_memℓp b v⟩ : H)‖ ^ 2 = ‖v‖ ^ 2 := by
      have hrpow := lp.norm_rpow_eq_tsum h2 (⟨embedFun b v, embedFun_memℓp b v⟩ : H)
      have h2eq : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
      rw [h2eq] at hrpow
      have hpow : ‖(⟨embedFun b v, embedFun_memℓp b v⟩ : H)‖ ^ (2 : ℕ) =
          ∑' n : ℕ, (embedFun b v n) ^ 2 := by
        calc
          ‖(⟨embedFun b v, embedFun_memℓp b v⟩ : H)‖ ^ (2 : ℕ)
              = ‖(⟨embedFun b v, embedFun_memℓp b v⟩ : H)‖ ^ (2 : ℝ) := by
                rw [Real.rpow_two]
          _ = ∑' n : ℕ, ‖embedFun b v n‖ ^ (2 : ℝ) := hrpow
          _ = ∑' n : ℕ, (embedFun b v n) ^ 2 := by
                congr 1; funext n; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rw [hpow]
      rw [← Equiv.tsum_eq (idxEquiv m.natAbs).symm (fun n => (embedFun b v n) ^ 2)]
      let T : Finset (ℕ × Idx m.natAbs) :=
        Finset.range k ×ˢ (Finset.univ : Finset (Idx m.natAbs))
      have hfin : (∑' p : ℕ × Idx m.natAbs, (embedFun b v ((idxEquiv m.natAbs).symm p)) ^ 2) =
          ∑ p ∈ T, (embedFun b v ((idxEquiv m.natAbs).symm p)) ^ 2 := by
        refine tsum_eq_sum fun p hp => ?_
        have hge : ¬ p.1 < k := by
          intro hlt
          exact hp (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt, Finset.mem_univ _⟩)
        simp [embedFun, hge]
      rw [hfin]
      have hcard_pos : (0 : ℝ) < (Fintype.card (Idx m.natAbs) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      calc
        ∑ p ∈ T, (embedFun b v ((idxEquiv m.natAbs).symm p)) ^ 2
            = ∑ q ∈ Finset.range k, ∑ x : Idx m.natAbs,
                (embedFun b v ((idxEquiv m.natAbs).symm (q, x))) ^ 2 := by
              rw [Finset.sum_product]
        _ = ∑ x : Idx m.natAbs, ∑ q ∈ Finset.range k,
                (embedFun b v ((idxEquiv m.natAbs).symm (q, x))) ^ 2 := by
              rw [Finset.sum_comm]
        _ = ∑ x : Idx m.natAbs, ∑ r : Fin k,
                ((Real.sqrt (Fintype.card (Idx m.natAbs)))⁻¹ * (star (wordOp b x) v) r) ^ 2 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              let f : ℕ → ℝ := fun q =>
                if hq : q < k then
                  ((Real.sqrt (Fintype.card (Idx m.natAbs)))⁻¹ *
                    (star (wordOp b x) v) ⟨q, hq⟩) ^ 2
                else 0
              have h1 : ∑ q ∈ Finset.range k,
                  (embedFun b v ((idxEquiv m.natAbs).symm (q, x))) ^ 2 =
                  ∑ q ∈ Finset.range k, f q := by
                refine Finset.sum_congr rfl fun q hq => ?_
                have hlt : q < k := Finset.mem_range.mp hq
                simp [embedFun, f, hlt]
              rw [h1, ← Fin.sum_univ_eq_sum_range f k]
              refine Finset.sum_congr rfl fun r _ => ?_
              simp [f, r.isLt]
        _ = ∑ x : Idx m.natAbs,
              (Fintype.card (Idx m.natAbs) : ℝ)⁻¹ * ‖star (wordOp b x) v‖ ^ 2 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [EuclideanSpace.norm_sq_eq]
              simp_rw [mul_pow, inv_pow, Real.sq_sqrt hcard_pos.le, Real.norm_eq_abs, sq_abs]
              rw [← Finset.mul_sum]
        _ = ∑ _x : Idx m.natAbs, (Fintype.card (Idx m.natAbs) : ℝ)⁻¹ * ‖v‖ ^ 2 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [norm_star_wordOp]
        _ = ‖v‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                mul_inv_cancel₀ hcard_pos.ne', one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma stable_regAction (m : ℤ) : Stable (regAction m) := by
  intro k b
  refine ⟨embedLI b, ?_, ?_⟩
  · intro v
    ext n
    change embedFun b (b.grade v) n =
      (regAction m).grade (embedLI b v) n
    simp only [regAction, signedPermOp_apply, one_mul]
    change embedFun b (b.grade v) n = embedFun b v (gradePerm m.natAbs n)
    unfold embedFun gradePerm
    simp only [Equiv.apply_symm_apply]
    split_ifs with hq
    · congr 1
      have h := congrArg (fun T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) =>
        (T v) ⟨(idxEquiv m.natAbs n).1, hq⟩)
        (star_wordOp_mul_grade b (idxEquiv m.natAbs n).2.1 (idxEquiv m.natAbs n).2.2)
      exact h
    · rfl
  · intro i v
    ext n
    change embedFun b (b.gen i v) n = (regAction m).gen i (embedLI b v) n
    simp only [regAction, signedPermOp_apply]
    change embedFun b (b.gen i v) n = regSgn m i n * embedFun b v (genPerm m.natAbs i n)
    unfold embedFun genPerm regSgn
    simp only [Equiv.apply_symm_apply]
    split_ifs with hq
    · have h := congrArg (fun T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) =>
        (T v) ⟨(idxEquiv m.natAbs n).1, hq⟩)
        (star_wordOp_mul_gen b i (idxEquiv m.natAbs n).2.1 (idxEquiv m.natAbs n).2.2)
      change (Real.sqrt (Fintype.card (Idx m.natAbs)))⁻¹ *
          ((star (wordOp b (idxEquiv m.natAbs n).2) * b.gen i) v) ⟨(idxEquiv m.natAbs n).1, hq⟩ =
        eps m * genSign m i (idxEquiv m.natAbs n).2 *
          ((Real.sqrt (Fintype.card (Idx m.natAbs)))⁻¹ *
            (star (wordOp b ((idxEquiv m.natAbs n).2.1, flipBit i (idxEquiv m.natAbs n).2.2)) v)
              ⟨(idxEquiv m.natAbs n).1, hq⟩)
      rw [h]
      simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · simp

end OMA.P_mo_62654_R1_H1

theorem OMA.solution : OMA.R_mo_62654_R1.H1 := fun m =>
  ⟨OMA.P_mo_62654_R1_H1.regAction m, OMA.P_mo_62654_R1_H1.stable_regAction m⟩
