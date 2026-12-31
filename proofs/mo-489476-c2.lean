import OMAStatements.S_mo_489476_c2

open Polynomial OMA.S_mo_489476_c2

namespace ShiftSearch
variable {n : ℕ}

private theorem available (n : ℕ) : ∃ solve : Sampler n, Exact solve := by
  classical
  let feasible := fun (E : Finset (Form n)) (z : Point n) =>
    ∀ f ∈ E, MvPolynomial.eval z f = 0
  refine ⟨fun E => if h : ∃ z, feasible E z then some h.choose else none, ?_⟩
  intro E
  dsimp only
  by_cases h : ∃ z, feasible E z
  · rw [dif_pos h]
    exact h.choose_spec
  · rw [dif_neg h]
    exact h

private theorem zeros (p : Polynomial (Form n)) (z : Point n) :
    (∀ f ∈ equations p, MvPolynomial.eval z f = 0) ↔
      p.map (MvPolynomial.eval z) = 0 := by
  constructor
  · intro h
    ext k
    rw [coeff_map, coeff_zero]
    by_cases hk : p.coeff k = 0
    · simp [hk]
    exact h _ (Finset.mem_image.mpr ⟨k, mem_support_iff.mpr hk, rfl⟩)
  · intro h f hf
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf
    rw [← coeff_map, h, coeff_zero]

private theorem samples (c : Index n → ℝ) (s : Finset (Index n)) (z : Point n) :
    (∀ f ∈ equations (residual c s), MvPolynomial.eval z f = 0) ↔
      expandRep (decode s z) = input c := by
  have comp : (MvPolynomial.eval z).comp (MvPolynomial.C : ℝ →+* Form n) =
      RingHom.id ℝ := by ext x; simp
  rw [zeros, OMA.S_mo_489476_c2.residual, Polynomial.map_sub, Polynomial.map_map, comp,
    Polynomial.map_id, sub_eq_zero, Polynomial.map_sum]
  simp [expandRep, decode, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub, apply_ite]

private theorem covers (q : Rep n) :
    ∃ z : Point n, decode (active q) z = q := by
  refine ⟨fun b => if b.1 then q.2 b.2 else q.1 b.2, ?_⟩
  apply Prod.ext
  · funext i
    by_cases hi : q.1 i = 0 <;> simp [decode, active, hi]
  · rfl

private theorem size (s : Finset (Index n)) (z : Point n) :
    (active (decode s z)).card ≤ s.card := by
  apply Finset.card_le_card
  intro i hi
  by_contra h
  simp [active, decode, h] at hi

theorem correct (solve : Sampler n) (hs : Exact solve) (c : Index n → ℝ)
    (ss : List (Finset (Index n))) :
    expandRep (search solve c ss) = input c ∧
    ∀ q : Rep n, expandRep q = input c → active q ∈ ss →
      (active (search solve c ss)).card ≤ (active q).card := by
  induction ss with
  | nil => simp [search, expandRep, input]
  | cons s ss ih =>
    have spec := hs (equations (residual c s))
    rw [search]
    cases he : solve (equations (residual c s)) with
    | none =>
      rw [he] at spec
      refine ⟨ih.1, ?_⟩
      intro q hq hm
      rcases List.mem_cons.mp hm with eq | ht
      · subst s
        obtain ⟨z, hz⟩ := covers q
        exact False.elim (spec ⟨z, (samples _ _ _).mpr (hz.symm ▸ hq)⟩)
      · exact ih.2 q hq ht
    | some z =>
      rw [he] at spec
      have hz := (samples c s z).mp spec
      dsimp only
      split
      · rename_i h
        refine ⟨hz, ?_⟩
        intro q hq hm
        rcases List.mem_cons.mp hm with eq | ht
        · rw [eq]; exact size s z
        · exact h.trans (ih.2 q hq ht)
      · rename_i h
        refine ⟨ih.1, ?_⟩
        intro q hq hm
        rcases List.mem_cons.mp hm with eq | ht
        · rw [eq]; exact (le_of_not_ge h).trans (size s z)
        · exact ih.2 q hq ht

end ShiftSearch

open ShiftSearch

theorem OMA.solution : type_of% @OMA.S_mo_489476_c2.main := by
  intro n
  refine ⟨available n, ?_⟩
  intro solve hs c
  have h := correct solve hs c (Finset.univ.powerset.toList)
  exact ⟨h.1, fun q hq => h.2 q hq (by simp)⟩
