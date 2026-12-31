import OMAStatements.S_mo_375795_c2

namespace OMA.S_mo_375795_c2
open Finset
variable {m n : ℕ}

private theorem reduction (sex : Fin m → Bool) (t : Profile m n) (b : Fin n → Bool) :
    feasible sex t b ↔ clauses sex t b := by
  unfold feasible clauses
  apply forall_congr'
  intro i
  let p := fun k => b (t i k) = sex i
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 3))) p
  rw [card_univ, Fintype.card_fin] at h
  change 2 ≤ (univ.filter p).card ↔ ∀ k l, k ≠ l → p k ∨ p l
  rw [show 2 ≤ (univ.filter p).card ↔ (univ.filter fun k => ¬p k).card ≤ 1 by omega,
    Finset.card_le_one]
  simp only [mem_filter, mem_univ, true_and]
  grind

private abbrev Witness (m : ℕ) :=
  Fin m × Fin 3 × Fin 3 × Fin m × Fin 3 × Fin m × Fin 3

private def hit (t : Profile m n) (w : Witness m) : Prop :=
  let (i,k,l,j,r,d,s) := w
  j ≠ i ∧ d ≠ i ∧ k ≠ l ∧ t i k = t j r ∧ t i l = t d s

private theorem witness (sex : Fin m → Bool) (t : Profile m n)
    (h : ¬ feasible sex t (color sex t)) : ∃ w, hit t w := by
  rw [reduction] at h
  unfold clauses at h
  push Not at h
  obtain ⟨i,k,l,hkl,hk,hl⟩ := h
  have hi : sex i = false := by
    by_contra! he
    have ht : sex i = true := by simpa using he
    apply hk
    rw [ht, color, decide_eq_true_eq]
    exact ⟨i, ht, k, rfl⟩
  rw [hi, color] at hk hl
  simp only [ne_eq, decide_eq_false_iff_not, not_not] at hk hl
  obtain ⟨j,hj,r,hr⟩ := hk
  obtain ⟨d,hd,s,hs⟩ := hl
  exact ⟨(i,k,l,j,r,d,s), by exact ⟨by grind, by grind, hkl, hr.symm, hs.symm⟩⟩

private abbrev PairDraw (n : ℕ) := Fin 2 ↪ Fin n

private def perm (a b : Fin n) (x : PairDraw n) : Equiv.Perm (Fin n) :=
  let e := Equiv.swap a (x 0)
  e.trans (Equiv.swap (e b) (x 1))

private theorem perm_left (a b : Fin n) (x : PairDraw n) (hab : a ≠ b) :
    perm a b x a = x 0 := by
  let e := Equiv.swap a (x 0)
  have he : e a = x 0 := Equiv.swap_apply_left _ _
  change Equiv.swap (e b) (x 1) (e a) = x 0
  rw [Equiv.swap_apply_of_ne_of_ne (e.injective.ne hab) (by rw [he]; exact x.injective.ne (by decide)), he]

private theorem perm_right (a b : Fin n) (x : PairDraw n) :
    perm a b x b = x 1 := Equiv.swap_apply_left _ _

private def changeRow (w : Witness m) (t : Profile m n) (x : PairDraw n) : Profile m n :=
  let (i,_,_,j,r,d,s) := w
  Function.update t i ((t i).trans (perm (t j r) (t d s) x).toEmbedding)

private theorem recover (w : Witness m) (t u : Profile m n) (x y : PairDraw n)
    (ht : hit t w) (hu : hit u w) (h : changeRow w t x = changeRow w u y) :
    t = u ∧ x = y := by
  obtain ⟨i,k,l,j,r,d,s⟩ := w
  obtain ⟨hj,hd,hkl,ha,hb⟩ := ht
  obtain ⟨_,_,_,hc,he⟩ := hu
  have other (z : Fin m) (hz : z ≠ i) : t z = u z := by
    simpa [changeRow, hz] using congrFun h z
  have row (q : Fin 3) :
      perm (t j r) (t d s) x (t i q) = perm (u j r) (u d s) y (u i q) := by
    simpa [changeRow] using congrArg (fun f : Fin 3 ↪ Fin n => f q) (congrFun h i)
  have xy : x = y := by
    ext q : 1
    fin_cases q
    · have hk := row k
      rw [ha, hc, perm_left _ _ _ (by rw [← ha, ← hb]; exact (t i).injective.ne hkl),
        perm_left _ _ _ (by rw [← hc, ← he]; exact (u i).injective.ne hkl)] at hk
      exact hk
    · have hl := row l
      rwa [hb, he, perm_right, perm_right] at hl
  refine ⟨?_, xy⟩
  funext z
  by_cases hz : z = i
  · subst z
    ext q : 1
    have eq := row q
    rw [other j hj, other d hd, xy] at eq
    exact (perm (u j r) (u d s) y).injective eq
  exact other z hz

/- Record two overlaps and replace the woman's two indicated balls by
an arbitrary ordered pair of distinct balls. The male rows stay fixed,
so the recorded positions determine the inverse permutation. -/
private theorem bound (sex : Fin m → Bool) (hn : 3 ≤ n) :
    failure n sex ≤ (81 : ℝ) * m ^ 3 / (n * ((n : ℝ) - 1)) := by
  classical
  let bad := (univ : Finset (Profile m n)).filter fun t => ¬ feasible sex t (color sex t)
  have hw (t : ↥bad) : ∃ w, hit t.val w :=
    witness sex t.val (mem_filter.mp t.property).2
  choose w hw using hw
  let f : ↥bad × PairDraw n → Witness m × Profile m n :=
    fun p => (w p.1, changeRow (w p.1) p.1.val p.2)
  have inj : Function.Injective f := by
    rintro ⟨t,x⟩ ⟨u,y⟩ h
    change (w t, changeRow (w t) t.val x) = (w u, changeRow (w u) u.val y) at h
    obtain ⟨e,g⟩ := Prod.mk.inj h
    rw [e] at g
    obtain ⟨a,b⟩ := recover (w u) t.val u.val x y (e ▸ hw t) (hw u) g
    exact Prod.ext (Subtype.ext a) b
  have cnt := Fintype.card_le_of_injective f inj
  have pairCard : Fintype.card (PairDraw n) = n * (n - 1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_succ, Nat.descFactorial_succ]
    simp [mul_comm]
  have witCard : Fintype.card (Witness m) = 81 * m ^ 3 := by
    simp only [Witness, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, pairCard, witCard] at cnt
  have ht : Nonempty (Fin 3 ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  have hp : 0 < Fintype.card (Profile m n) := Fintype.card_pos
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  change (bad.card : ℝ) / Fintype.card (Profile m n) ≤ _
  apply (div_le_div_iff₀ (by positivity) (mul_pos (by linarith) (by linarith))).2
  have cast := Nat.cast_le (α := ℝ) |>.mpr cnt
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at cast
  exact cast

private theorem small (sex : Fin m → Bool) (hn : 3 ≤ n) {ε : ℝ} (he : 0 < ε)
    (h : 162 * (m : ℝ) ^ 3 < ε * (n : ℝ) ^ 2) : failure n sex < ε := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  apply lt_of_le_of_lt (bound sex hn)
  apply (div_lt_iff₀ (mul_pos (by linarith) (by linarith))).2
  have g : (n : ℝ) ^ 2 ≤ 2 * (n * ((n : ℝ) - 1)) := by nlinarith
  linarith [mul_le_mul_of_nonneg_left g he.le]

end OMA.S_mo_375795_c2

open OMA.S_mo_375795_c2

theorem OMA.solution : type_of% @OMA.S_mo_375795_c2.main := by
  refine ⟨fun _ _ => reduction, fun _ _ => bound, ?_, ?_⟩
  · intro ε he
    obtain ⟨M,hM⟩ := exists_nat_gt (162 / ε)
    refine ⟨max M 3, ?_⟩
    intro m hm n hn sex
    have hm' : 162 / ε < (m : ℝ) := hM.trans_le (by exact_mod_cast (le_trans (le_max_left _ _) hm : M ≤ m))
    have pos : 0 < m := by exact_mod_cast (lt_trans (by positivity) hm' : (0 : ℝ) < m)
    by_cases h3 : 3 ≤ n
    · apply small sex h3 he
      have sq : (m : ℝ) ^ 2 ≤ n := by exact_mod_cast hn
      have g := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hm') (show 0 < (m : ℝ) ^ 3 by positivity)
      have gg := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) sq 2) he.le
      linarith
    · have : 3 ≤ m := le_trans (le_max_right _ _) hm
      nlinarith
  · intro m ε he
    obtain ⟨N,hN⟩ := exists_nat_gt (162 * (m : ℝ) ^ 3 / ε)
    refine ⟨max N 3, ?_⟩
    intro n hn sex
    have h3 : 3 ≤ n := le_trans (le_max_right _ _) hn
    apply small sex h3 he
    have hn2 : N ≤ n ^ 2 := by have : N ≤ n := le_trans (le_max_left _ _) hn; nlinarith
    rw [mul_comm ε]
    exact (div_lt_iff₀ he).mp (hN.trans_le (by exact_mod_cast hn2))
