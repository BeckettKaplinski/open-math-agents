import OMAStatements.S_mo_486207
import Mathlib

open OMA.S_mo_486207 LinearMap

variable {A : Type} [CommRing A] {r s : ℕ} (D : Matrix (Fin s) (Fin r) A) {M : Type} [AddCommGroup M] [Module A M]

-- Maps out of the cokernel are the cocycles.
noncomputable def ev : (repMod D →ₗ[A] M) ≃ₗ[A] H0 D M where
  toFun f := ⟨fun j => f (Submodule.Quotient.mk fun k => if j = k then 1 else 0), by
    ext i
    have := (f ∘ₗ Submodule.mkQ _).pi_apply_eq_sum_univ (D i)
    rw [comp_apply, show Submodule.mkQ (range (Matrix.mulVecLin D.transpose)) (D i) = 0 from (Submodule.Quotient.mk_eq_zero _).2 ⟨Pi.single i 1, by simp; rfl⟩, map_zero] at this
    exact this.symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := Submodule.liftQ _ (Fintype.linearCombination A v.1) (range_le_ker_iff.2 (by
    ext i
    simp [Fintype.linearCombination_apply]; exact congrFun v.2 i))
  left_inv f := by
    ext j
    simp
    congr
    ext
    simp [Pi.single_apply, eq_comm]
  right_inv v := by ext; simp [Fintype.linearCombination_apply]

lemma pull (u : H0 D A) : ⇑(pullbackMap D u M) = ev D ∘ (dualUnit D u).smulRight := by
  ext m j
  simp [pullbackMap, ev, dualUnit]

lemma fib {Q : Type} [AddCommGroup Q] [Module A Q] [Module.Finite A Q] (φ : Q →ₗ[A] A)
    (H : ∀ (I : Ideal A) [I.IsMaximal], Function.Bijective (φ.smulRight : A ⧸ I → _)) : ∃ q, φ q = 1 ∧ ∀ x, φ x • q = x := by
  have ⟨q, h⟩ : ∃ q, φ q = 1 := by
    by_contra n
    obtain ⟨I, i, l⟩ := Ideal.exists_le_maximal (range φ) fun h => n (h ▸ trivial : 1 ∈ range φ)
    exact (Ideal.ne_top_iff_one I).1 i.ne_top (Ideal.Quotient.eq_zero_iff_mem.1 ((H I).1 (LinearMap.ext fun x => by
      simpa [Algebra.smul_def] using Ideal.Quotient.eq_zero_iff_mem.2 (l ⟨x, rfl⟩) : φ.smulRight (1 : A ⧸ I) = φ.smulRight 0)))
  refine ⟨q, h, fun x => ?_⟩
  have t : Submodule.span A {q} = ⊤ := by
    by_contra n
    obtain ⟨P, c, l⟩ := (eq_top_or_exists_le_coatom _).resolve_left n
    obtain ⟨I, _, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 c)
    obtain ⟨m, g⟩ := (H I).2 (e ∘ₗ P.mkQ)
    have k := congr($g q)
    simp [h, (Submodule.Quotient.mk_eq_zero P).2 (l (Submodule.mem_span_singleton_self q))] at k
    exact c.1 (eq_top_iff.2 fun x _ => by simpa [k] using congr($g x).symm)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (t ▸ trivial : x ∈ Submodule.span A {q})
  simp [h]

lemma cyc {k : ℕ} [NeZero k] {X : Type} (f : Fin k → X) (h : ∀ i, f i = f (i + 1)) (i) : f i = f 0 := by
  obtain _ | k := k
  · exact i.elim0
  · exact Fin.induction rfl (fun i g => by rw [← Fin.coeSucc_eq_succ, ← h, g]) i

lemma dif {k : ℕ} [NeZero k] (v : Fin k → M) i : dM (neronGonDiff A k) M v i = v i - v (i + 1) := by
  simp [dM, neronGonDiff, sub_smul, Finset.sum_sub_distrib]

theorem OMA.solution : type_of% @OMA.S_mo_486207.main := by
  refine ⟨fun A _ r s D M _ _ => ⟨⟨(ev D).symm⟩, inferInstance⟩, fun A _ r s D u h => ?_, ⟨fun A _ r s D u h I _ => h _, fun I i => ?_, fun u h => ?_⟩, fun A _ k _ M _ _ => ⟨⟨fun x y h => ?_, fun v => ⟨v.1 0, ?_⟩⟩, ?_⟩⟩
  · simp only [pull, EquivLike.comp_bijective] at *
    obtain ⟨q, a, b⟩ := fib _ h
    have t (M : Type) [AddCommGroup M] [Module A M] : Function.Bijective ((dualUnit D u).smulRight : M → _) :=
      ⟨fun m n h => by simpa [a] using congr($h q), fun f => ⟨f q, by ext x; simp [← map_smul, b]⟩⟩
    exact ⟨⟨fun x y h => by rw [← b x, h, b], fun x => ⟨x • q, by simp [a]⟩⟩, t, fun B _ _ => t B⟩
  · have : (2 : ZMod 4) ∈ I := or_self_iff.1 (i.isPrime.mem_or_mem_of_mul_eq_zero (by decide))
    refine ⟨(LinearEquiv.ofTop _ (ker_eq_top.2 ?_)).trans (LinearEquiv.funUnique (Fin 1) _ _)⟩
    ext v i
    simp [dM, Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem.2 this]
  · refine absurd (@h.1 2 0 (Subtype.ext (funext fun j => ?_))) (by decide)
    change u.1 j * 2 = u.1 j * 0
    simpa [dM, mul_comm, Subsingleton.elim j 0] using congrFun u.2 j
  · simpa [pullbackMap, neronGonUnit] using congr($h.1 0)
  · ext i
    simpa [pullbackMap, neronGonUnit] using (cyc v.1 (fun j => sub_eq_zero.1 ((dif (A := A) _ _).symm.trans (congrFun v.2 j))) i).symm
  · refine ⟨.ofLinearMap (Submodule.liftQ _ (∑ i, proj i) (range_le_ker_iff.2 (LinearMap.ext fun v => ?_))) (Submodule.mkQ _ ∘ₗ single A (fun _ => M) 0) ?_ ?_⟩
    · simpa [dif, sub_eq_zero] using (Equiv.sum_comp (Equiv.addRight (1 : Fin k)) v).symm
    · ext
      simp
    · ext i x
      have := cyc (fun i => Submodule.mkQ (range (dM (neronGonDiff A k) M)) (Pi.single i x)) (fun i => ?_) i
      · simpa using this.symm
      · refine (Submodule.Quotient.eq _).2 ⟨-Pi.single (i+1) x, ?_⟩
        ext j
        simp [dif, Pi.single_apply, sub_eq_add_neg, add_comm]
