import OMAStatements.S_mo_439519

-- Idea: even indices on one short arc of radius sqrt 2, odd indices on an arc in the orthogonal plane.
-- All m^2 cross pairs are edges lying in no triangle, so b_1 is at least m^2 - 2m.

open OMA.S_mo_439519

noncomputable def u (i : ℕ) : ℝ := 1 / (i + 1)
noncomputable def v (i : ℕ) : ℝ := √(2 - u i ^ 2)

lemma I {i j} (h : u i = u j) : i = j := by simpa [u] using h

lemma C (i) : u i ^ 2 + v i ^ 2 = 2 := by
  have : u i ≤ 1 := by simp [u, inv_le_one_iff₀]
  have : 0 ≤ u i := by unfold u; positivity
  rw [v, Real.sq_sqrt (by nlinarith)]
  ring

lemma K {a b c : ℕ} {p q r s : ℝ} (h : (p - u a) ^ 2 + (q - v a) ^ 2 + r ^ 2 + s ^ 2 ≤ 1)
    (i : (r - u b) ^ 2 + (s - v b) ^ 2 + p ^ 2 + q ^ 2 ≤ 1)
    (j : (p - u c) ^ 2 + (q - v c) ^ 2 + r ^ 2 + s ^ 2 ≤ 1) : c = a :=
  I (by
    have : (u c - u a) ^ 2 ≤ 0 := by
      linarith [sq_nonneg (r - u b / 2), sq_nonneg (s - v b / 2), sq_nonneg (p - (u a + u c) / 4),
        sq_nonneg (q - (v a + v c) / 4), sq_nonneg (v c - v a), C a, C b, C c]
    nlinarith)

noncomputable def T (m) : Fin (2 * m) ↪ EuclideanSpace ℝ (Fin 4) :=
  ⟨fun i => if Even i.1 then !₂[u i, v i, 0, 0] else !₂[0, 0, u i, v i], fun i j h => Fin.ext (I (by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0 + x 2) h
    dsimp only at this
    split_ifs at this <;> simpa using this))⟩

lemma D {m} (y i) : dist y (T m i) ≤ 1 ↔ if Even i.1 then (y 0 - u i) ^ 2 + (y 1 - v i) ^ 2 + y 2 ^ 2 + y 3 ^ 2 ≤ 1
    else (y 2 - u i) ^ 2 + (y 3 - v i) ^ 2 + y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by
  change dist y (ite _ _ _) ≤ 1 ↔ _
  split_ifs <;> simp [EuclideanSpace.dist_eq, Fin.sum_univ_four, Real.dist_eq]
  ring_nf

lemma F (m) : m * m ≤ cechBetti (T m) 1 + 2 * m := by
  classical
  let _ := Fintype.ofFinite (CechSimplex (T m) 0)
  let _ := Fintype.ofFinite (CechSimplex (T m) 1)
  let _ := Fintype.ofFinite (CechSimplex (T m) 2)
  let a (x : Fin m) : Fin (2 * m) := ⟨2 * x, by omega⟩
  let b (x : Fin m) : Fin (2 * m) := ⟨2 * x + 1, by omega⟩
  let g (x : Fin m × Fin m) : CechSimplex (T m) 1 := ⟨{a x.1, b x.2},
    Finset.card_pair (by simp [a, b]; omega), !₂[u (2 * x.1) / 2, v (2 * x.1) / 2, u (2 * x.2 + 1) / 2, v (2 * x.2 + 1) / 2], by
      have := C (2 * x.1)
      have := C (2 * x.2 + 1)
      simp [D, a, b]
      constructor <;> linarith⟩
  have i : g.Injective := by
    intro x y h
    have h := Subtype.mk.inj h
    simp [Finset.ext_iff] at h
    have := h (a x.1)
    have := h (b x.2)
    simp [a, b] at *
    grind
  have r : cechBoundaryRank (T m) 1 ≤ (Finset.univ.image g)ᶜ.card := by
    apply Matrix.rank_le_card_of_support_subset
    intro x h
    simp
    rintro c d rfl
    refine h (funext fun ⟨t, _, y, k⟩ => Finset.sum_eq_zero fun i j => if_neg fun e => ?_)
    have e : t.erase i = {a c, b d} := e
    have A := k (a c) (Finset.mem_of_mem_erase (a := i) (by simp [e]))
    have B := k (b d) (Finset.mem_of_mem_erase (a := i) (by simp [e]))
    have N := Finset.notMem_erase i t
    have J := k i j
    simp [e, Fin.ext_iff, D, a, b] at A B N J
    split at J
    · exact N.1 (K A B J)
    · exact N.2 (K B A J)
  have q : cechBoundaryRank (T m) 0 ≤ 2 * m := by
    apply (Matrix.rank_le_card_height _).trans
    simpa using Fintype.card_le_of_injective (fun s : CechSimplex (T m) 0 => (⟨s.1, s.2.1⟩ : {s : Finset (Fin (2 * m)) // s.card = 1})) fun s t h => Subtype.ext (Subtype.mk.inj h)
  have := (Finset.univ.image g).card_add_card_compl
  rw [Finset.card_image_of_injective _ i, ← Nat.card_eq_fintype_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
  change _ ≤ Nat.card (CechSimplex (T m) 1) - cechBoundaryRank (T m) 0 - cechBoundaryRank (T m) 1 + _
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439519.main) := by
  intro h
  have ⟨c, h⟩ := h 4 1 (by simp) (by simp)
  have ⟨m, i⟩ := exists_nat_gt (2 * |c| + 2)
  have h := h _ (T m)
  have j : (m * m : ℝ) ≤ cechBetti (T m) 1 + 2 * m := mod_cast F m
  push_cast at h
  nlinarith [abs_nonneg c, le_abs_self c]
