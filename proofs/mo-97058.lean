import OMAStatements.S_mo_97058
import Mathlib

-- Problem: mo-97058
-- Upstream: https://mathoverflow.net/questions/97058
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

-- Idea: turn the hand-made KField into a Mathlib Field instance, so that grind settles
-- the coordinate computations; the Betti part is an evaluation at t = -1.

open OMA.S_mo_97058

lemma A (p q) : polyEvalNegOne (polyAdd p q) = polyEvalNegOne p + polyEvalNegOne q := by
  fun_induction polyAdd <;> grind [polyEvalNegOne]

lemma S (n p) : polyEvalNegOne (polyShift (2*n) p) = polyEvalNegOne p := by
  induction n <;> grind [polyShift, polyEvalNegOne]

lemma B (d) : polyEvalNegOne (bbPoincare d) = polyEvalNegOne (fixedBetti d) := by
  induction d <;> simp_all [bbPoincare, fixedBetti, A, S]

lemma Z (p) (h : ∀ k, polyCoeff p k = 0) : polyEvalNegOne p = 0 := by
  induction p with
  | nil => rfl
  | cons a p i => grind [h 0, i fun k => h (k+1), polyEvalNegOne, polyCoeff]

lemma E (p q) (h : polyEq p q) : polyEvalNegOne p = polyEvalNegOne q := by
  induction p generalizing q with
  | nil => exact (Z q fun k => (h k).symm).symm
  | cons a p i =>
    cases q with
    | nil => exact Z _ h
    | cons b q => grind [h 0, i q fun k => h (k+1), polyEvalNegOne, polyCoeff]

lemma I (d) (h : AllIsolated d) : fixedBetti d = if d = [] then [] else [↑d.length] := by
  unfold AllIsolated at h
  induction d <;> grind [fixedBetti, polyAdd]

theorem OMA.solution : type_of% @OMA.S_mo_97058.main := by
  classical
  refine ⟨?_, fun K ⟨l, hl, hn⟩ => ?_, ⟨fun _ => rfl, by decide⟩, fun a b h => ?_⟩
  · refine ⟨⟨Fin 3, 0, 1, (· + ·), (- ·), (· * ·), id, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, 2, ?_⟩ <;> decide
  · let _ := @Field.ofMinimalAxioms _ ⟨K.add⟩ ⟨K.mul⟩ ⟨K.neg⟩ ⟨fun a => if a = K.zero then a else K.inv a⟩ ⟨K.zero⟩ ⟨K.one⟩
      K.add_assoc K.zero_add K.add_left_neg K.mul_assoc K.mul_comm K.one_mul (fun a h => (congrArg (K.mul a) (if_neg h)).trans (K.mul_inv_cancel a h)) (if_pos rfl) K.left_distrib ⟨_, _, K.one_ne_zero⟩
    have ⟨m, d, g, z, o⟩ : (∀ a b, K.mul a b = a * b) ∧ (∀ a b, K.add a b = a + b) ∧ (∀ a, K.neg a = -a) ∧ K.zero = 0 ∧ K.one = 1 := by and_intros <;> intros <;> rfl
    have P {a b u v} (h : a ≠ K.zero ∨ b ≠ K.zero) (i : u ≠ K.zero ∨ v ≠ K.zero) (j : K.mul a v = K.mul b u) : ProjEq K a b u v := by
      by_cases a = 0
      · exact ⟨v / b, by grind⟩
      · exact ⟨u / a, by grind⟩
    refine ⟨fun a b c h => ?_, fun p h => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · grind [flopTransitionJacDet, det3x3, ksub, K.mul_inv_cancel _ (mul_ne_zero h h : K.mul c c ≠ _)]
    · by_cases i : p.x ≠ K.zero ∨ p.z ≠ K.zero
      · exact ⟨⟨p, _, _, i, K.mul_comm _ _, by grind [p.eq_cone]⟩, rfl, by rintro q rfl; exact ⟨rfl, P i q.uv_ne q.eq1⟩⟩
      · have i : p.w ≠ K.zero ∨ p.y ≠ K.zero := by grind [isSmoothPt]
        exact ⟨⟨p, _, _, i, p.eq_cone, K.mul_comm _ _⟩, rfl, by rintro q rfl; exact ⟨rfl, P i q.uv_ne q.eq2⟩⟩
    · by_cases i : p.x ≠ K.zero ∨ p.w ≠ K.zero
      · exact ⟨⟨p, _, _, i, K.mul_comm _ _, by grind [p.eq_cone]⟩, rfl, by rintro q rfl; exact ⟨rfl, P i q.st_ne q.eq1⟩⟩
      · have i : p.z ≠ K.zero ∨ p.y ≠ K.zero := by grind [isSmoothPt]
        exact ⟨⟨p, _, _, i, by grind [p.eq_cone], K.mul_comm _ _⟩, rfl, by rintro q rfl; exact ⟨rfl, P i q.st_ne q.eq2⟩⟩
    · rintro ⟨⟨x, y, z, w, _⟩, u, v, n, i, j⟩
      simp only [isFixedY1, Y1Eq, actY1, actX, ConifoldPt.mk.injEq]
      exact ⟨fun h => by grind [h l hl], fun h _ _ => ⟨by grind, P n n (K.mul_comm _ _)⟩⟩
    · have k χ (h : IsLocallyConstF1 K χ) q (i : isFixedY1 K q) : χ q = χ ⟨conifoldOrigin K, K.one, K.one, .inl K.one_ne_zero, rfl, rfl⟩ :=
        (h.2.1 q i ⟨conifoldOrigin K, _, _, q.uv_ne, by grind [conifoldOrigin], by grind [conifoldOrigin]⟩ rfl (P q.uv_ne q.uv_ne (K.mul_comm _ _))).trans
          (q.uv_ne.elim (h.2.2.1 _ _ rfl rfl · K.one_ne_zero) (h.2.2.2 _ _ rfl rfl · K.one_ne_zero))
      exact fun χ h p q i j => (k χ h p i).trans (k χ h q j).symm
    · rintro ⟨⟨x, y, z, w, _⟩, u, v, n, i, j⟩
      simp only [isFixedY2, Y2Eq, actY2, actX, ConifoldPt.mk.injEq, isF2Comp0, isF2Comp1, conifoldOrigin]
      exact ⟨fun h => by grind [h l hl, ProjEq], fun h k r => ⟨by grind, P (by grind) n (by grind)⟩⟩
    · grind [isF2Comp0, isF2Comp1, Y2Pt]
    · refine ⟨⟨conifoldOrigin K, K.one, K.zero, .inl K.one_ne_zero, ?_, ?_⟩, ⟨rfl, rfl⟩, fun q ⟨p, t⟩ => ⟨p.symm, P (.inl K.one_ne_zero) q.st_ne ?_⟩⟩ <;> grind [conifoldOrigin]
    · refine fun y w => ⟨⟨⟨K.zero, y, K.zero, w, ?_⟩, K.zero, K.one, .inr K.one_ne_zero, ?_, ?_⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩ <;> grind
    · rintro a b ⟨p, d, hd, s, t⟩
      grind [isF2Comp0, isF2Comp1]
  · have e := E _ _ h
    rw [B, B] at e
    exact ⟨e, fun i j => by grind [I a i, I b j, polyEvalNegOne, polyEq, List.length_eq_zero_iff]⟩
