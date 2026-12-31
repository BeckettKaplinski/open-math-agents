import OMAStatements.S_mo_286132_c2

open OMA.S_mo_286132_c2
open scoped BigOperators

namespace OMA

private abbrev Mat (n : ℕ) := Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ

private theorem entry (n : ℕ) (σ : Equiv.Perm (Fin n)) (i a j b : Fin n) :
    permPoint n σ (i,a) (j,b) = if σ i = a ∧ σ j = b then 1 else 0 := rfl

private theorem point_eqs (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ListedEquations n (permPoint n σ) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [entry, eq_comm]
  · intro i a b hab
    rw [entry, if_neg]
    exact fun h => hab (h.1.symm.trans h.2)
  · intro i j hij k
    rw [entry, if_neg]
    exact fun h => hij (σ.injective (h.1.trans h.2.symm))
  · intro i j _
    simp [entry, ite_and, Finset.sum_ite_irrel, eq_comm]
  · intro i j _ p
    by_cases h : σ i = j
    · simp [entry, h, ← Equiv.eq_symm_apply]
    · simp [entry, h]
  · ext ⟨i,a⟩ ⟨j,b⟩
    change permPoint n σ (j,b) (i,a) = permPoint n σ (i,a) (j,b)
    simp [entry, and_comm]

private def weighted {n : ℕ} (w : Equiv.Perm (Fin n) → ℝ) : Mat n :=
  ∑ σ, w σ • permPoint n σ

private theorem weighted_entry {n : ℕ} (w : Equiv.Perm (Fin n) → ℝ) (i a j b : Fin n) :
    weighted w (i,a) (j,b) = ∑ σ, if σ i = a ∧ σ j = b then w σ else 0 := by
  classical
  simp [weighted, Matrix.sum_apply, Matrix.smul_apply, entry, mul_ite]

private theorem signed {n : ℕ} {M : Mat n} :
    M ∈ affineSpan ℝ (Set.range (permPoint n)) ↔
    ∃ w : Equiv.Perm (Fin n) → ℝ, ∑ σ, w σ = 1 ∧ weighted w = M := by
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype h
    exact ⟨w, hw, (Finset.affineCombination_eq_linear_combination _ _ _ hw).symm.trans he.symm⟩
  · rintro ⟨w, hw, rfl⟩
    have h := affineCombination_mem_affineSpan hw (permPoint n)
    rwa [Finset.affineCombination_eq_linear_combination _ _ _ hw] at h

private theorem positive {n : ℕ} {w : Equiv.Perm (Fin n) → ℝ}
    (h0 : ∀ σ, 0 ≤ w σ) (hw : ∑ σ, w σ = 1) :
    weighted w ∈ convexHull ℝ (Set.range (permPoint n)) := by
  have h := affineCombination_mem_convexHull (s := Finset.univ) (v := permPoint n)
    (fun σ _ => h0 σ) hw
  rwa [Finset.affineCombination_eq_linear_combination _ _ _ hw] at h

private theorem sum_weighted {n : ℕ} {ι : Type*} [Fintype ι]
    (w : Equiv.Perm (Fin n) → ℝ) (r s : ι → Fin n × Fin n) :
    (∑ i, weighted w (r i) (s i)) =
      ∑ σ, w σ * ∑ i, permPoint n σ (r i) (s i) := by
  simp only [weighted, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

private theorem eqs_weighted {n : ℕ} {w : Equiv.Perm (Fin n) → ℝ} (hw : ∑ σ, w σ = 1) :
    ListedEquations n (weighted w) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [sum_weighted]
    simp_rw [(point_eqs n _).1 i, mul_one, hw]
  · intro i a b hab
    simp [weighted, Matrix.sum_apply, Matrix.smul_apply, (point_eqs n _).2.1 i a b hab]
  · intro i j hij k
    simp [weighted, Matrix.sum_apply, Matrix.smul_apply, (point_eqs n _).2.2.1 i j hij k]
  · intro i j hij
    simp_rw [sum_weighted]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (point_eqs n _).2.2.2.1 i j hij, mul_one, hw]
  · intro i j hij p
    rw [sum_weighted, sum_weighted]
    simp_rw [(point_eqs n _).2.2.2.2.1 i j hij p]
  · ext r s
    change weighted w s r = weighted w r s
    simp only [weighted, Matrix.sum_apply, Matrix.smul_apply]
    exact Finset.sum_congr rfl fun σ _ =>
      congrArg (w σ • ·) (congrFun (congrFun (point_eqs n σ).2.2.2.2.2 s) r).symm

private theorem small (n : ℕ) (hn : n ≤ 3) (M : Mat n)
    (hM : M ∈ affineSpan ℝ (Set.range (permPoint n))) (h0 : ∀ r s, 0 ≤ M r s) :
    M ∈ convexHull ℝ (Set.range (permPoint n)) := by
  classical
  obtain ⟨w, hw, rfl⟩ := signed.mp hM
  refine positive ?_ hw
  intro σ
  have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hn' with rfl | rfl | rfl | rfl
  · rw [Subsingleton.elim σ 1, show w 1 = 1 by simpa [Finset.univ_unique] using hw]
    norm_num
  · rw [Subsingleton.elim σ 1, show w 1 = 1 by simpa [Finset.univ_unique] using hw]
    norm_num
  all_goals
    have h := h0 (0, σ 0) (1, σ 1)
    rw [weighted_entry] at h
    have uniq (τ : Equiv.Perm _) : (τ 0 = σ 0 ∧ τ 1 = σ 1) ↔ τ = σ := by
      refine ⟨?_, fun e => e ▸ ⟨rfl,rfl⟩⟩
      rintro ⟨h₀,h₁⟩
      apply Equiv.ext
      intro i
      fin_cases i
      · exact h₀
      · exact h₁
      all_goals
        by_contra h₂
        obtain ⟨j, hj⟩ := σ.surjective (τ 2)
        fin_cases j
        · exact (by decide : (0 : Fin 3) ≠ 2) (τ.injective (h₀.trans hj))
        · exact (by decide : (1 : Fin 3) ≠ 2) (τ.injective (h₁.trans hj))
        · exact h₂ hj.symm
    simpa only [uniq, Finset.sum_ite_eq', Finset.mem_univ, if_true] using h

private def pairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p => p.1 < p.2

private theorem pairs_card : pairs.card = 6 := by decide

private theorem avoid (i j : Fin n) (e : Fin 4 ↪ Fin n) :
    ∃ p ∈ pairs, e p.1 ≠ i ∧ e p.2 ≠ i ∧ e p.1 ≠ j ∧ e p.2 ≠ j := by
  let s : Finset (Fin n) := ((Finset.univ.map e).erase i).erase j
  have hs : 1 < s.card := by
    have h₁ := Finset.card_erase_add_one (s := Finset.univ.map e) (a := i)
    have h₂ := Finset.card_erase_add_one (s := (Finset.univ.map e).erase i) (a := j)
    have hb₁ := Finset.card_le_card (Finset.erase_subset i (Finset.univ.map e))
    have hb₂ := Finset.card_le_card (Finset.erase_subset j ((Finset.univ.map e).erase i))
    by_cases hi : i ∈ Finset.univ.map e <;>
      by_cases hj : j ∈ (Finset.univ.map e).erase i <;>
      simp_all [s, Finset.erase_eq_of_notMem] <;> omega
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hs
  simp [s] at hx hy
  obtain ⟨hxj,hxi,a,ha⟩ := hx
  obtain ⟨hyj,hyi,b,hb⟩ := hy
  subst x
  subst y
  rcases lt_or_gt_of_ne (fun h => hxy (congrArg e h)) with hab | hba
  · exact ⟨(a,b), by simpa [pairs], hxi,hyi,hxj,hyj⟩
  · exact ⟨(b,a), by simpa [pairs], hyi,hxi,hyj,hxj⟩

private def score (f : Fin 4 → Fin 5) : ℤ :=
  (∑ p ∈ pairs, if f p.1 = p.2.castSucc ∧ f p.2 = p.1.castSucc then 1 else 0) -
  ((if f 0 = (1 : Fin 4).castSucc ∧ f 2 = (3 : Fin 4).castSucc then 1 else 0) +
   (if f 0 = (2 : Fin 4).castSucc ∧ f 1 = (3 : Fin 4).castSucc then 1 else 0) +
   (if f 0 = (3 : Fin 4).castSucc ∧ f 1 = (2 : Fin 4).castSucc then 1 else 0))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem score_le : ∀ a b c d : Fin 5, score ![a,b,c,d] ≤ 1 := by decide

private noncomputable def decode (e : Fin 4 ↪ Fin n) (x : Fin n) : Fin 5 := by
  classical
  exact if h : ∃ i, e i = x then (Classical.choose h).castSucc else 4

private theorem decode_eq (e : Fin 4 ↪ Fin n) (x : Fin n) (i : Fin 4) :
    decode e x = i.castSucc ↔ x = e i := by
  classical
  unfold decode
  split_ifs with h
  · rw [Fin.castSucc_inj]
    exact ⟨fun he => (Classical.choose_spec h).symm.trans (congrArg e he),
      fun he => e.injective ((Classical.choose_spec h).trans he)⟩
  · refine ⟨fun he => ?_, fun he => (h ⟨i,he.symm⟩).elim⟩
    have hv := congrArg Fin.val he
    change 4 = i.val at hv
    omega

private noncomputable def ev (r s : Fin n × Fin n) : Mat n →ₗ[ℝ] ℝ where
  toFun M := M r s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem ev_apply (r s : Fin n × Fin n) (M : Mat n) : ev r s M = M r s := rfl

private noncomputable def test (e : Fin 4 ↪ Fin n) : Mat n →ₗ[ℝ] ℝ :=
  (∑ p ∈ pairs, ev (e p.1,e p.2) (e p.2,e p.1)) -
  (ev (e 0,e 1) (e 2,e 3) + ev (e 0,e 2) (e 1,e 3) + ev (e 0,e 3) (e 1,e 2))

private theorem test_point (e : Fin 4 ↪ Fin n) (σ : Equiv.Perm (Fin n)) :
    test e (permPoint n σ) = (score (fun i => decode e (σ (e i))) : ℝ) := by
  classical
  simp only [test, score, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply,
    ev_apply, entry, decode_eq]
  push_cast
  rfl

private theorem test_hull (e : Fin 4 ↪ Fin n) (M : Mat n)
    (hM : M ∈ convexHull ℝ (Set.range (permPoint n))) : test e M ≤ 1 := by
  apply convexHull_min (t := (test e) ⁻¹' Set.Iic 1) _ ((convex_Iic 1).linear_preimage (test e)) hM
  rintro _ ⟨σ,rfl⟩
  change test e (permPoint n σ) ≤ 1
  rw [test_point]
  exact_mod_cast (show score (fun i => decode e (σ (e i))) ≤ 1 from by
    let f : Fin 4 → Fin 5 := fun i => decode e (σ (e i))
    change score f ≤ 1
    have hf : f = ![f 0,f 1,f 2,f 3] := by
      funext i
      fin_cases i <;> rfl
    simpa only [← hf] using score_le (f 0) (f 1) (f 2) (f 3))

private noncomputable def witness (e : Fin 4 ↪ Fin n) : Mat n :=
  (1 / 5 : ℝ) • ((∑ p ∈ pairs, permPoint n (Equiv.swap (e p.1) (e p.2))) - permPoint n 1)

private theorem witness_span (e : Fin 4 ↪ Fin n) :
    witness e ∈ affineSpan ℝ (Set.range (permPoint n)) := by
  classical
  let v : Option {p // p ∈ pairs} → Mat n :=
    fun p => permPoint n (p.elim 1 fun q => Equiv.swap (e q.val.1) (e q.val.2))
  let w : Option {p // p ∈ pairs} → ℝ := fun p => p.elim (-1/5) (fun _ => 1/5)
  have hw : ∑ p, w p = 1 := by
    rw [Fintype.sum_option]
    simp [w, Fintype.card_coe, pairs_card]
    norm_num
  have h := affineCombination_mem_affineSpan hw v
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at h
  have hv : (∑ p, w p • v p) = witness e := by
    rw [Fintype.sum_option, witness, smul_sub, Finset.smul_sum, ← Finset.sum_attach pairs]
    simp [w, v, sub_eq_add_neg, add_comm, neg_div]
  rw [hv] at h
  refine affineSpan_mono ℝ ?_ h
  rintro _ ⟨p,rfl⟩
  exact Set.mem_range_self _

private theorem witness_nonneg (e : Fin 4 ↪ Fin n) (r s : Fin n × Fin n) :
    0 ≤ witness e r s := by
  classical
  rcases r with ⟨i,a⟩
  rcases s with ⟨j,b⟩
  simp only [witness, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul, entry]
  apply mul_nonneg (by norm_num)
  apply sub_nonneg.mpr
  split_ifs with h
  · obtain ⟨p,hp,hi₁,hi₂,hj₁,hj₂⟩ := avoid i j e
    have he : Equiv.swap (e p.1) (e p.2) i = a ∧ Equiv.swap (e p.1) (e p.2) j = b := by
      simpa [Equiv.swap_apply_of_ne_of_ne hi₁.symm hi₂.symm,
        Equiv.swap_apply_of_ne_of_ne hj₁.symm hj₂.symm] using h
    simpa [he] using
      (Finset.single_le_sum (f := fun q : Fin 4 × Fin 4 =>
        if Equiv.swap (e q.1) (e q.2) i = a ∧ Equiv.swap (e q.1) (e q.2) j = b
          then (1 : ℝ) else 0) (fun q _ => by positivity) hp)
  · exact Finset.sum_nonneg fun q _ => by positivity

private theorem score_one (p : Fin 4 × Fin 4) :
    p ∈ pairs → score (fun i => (Equiv.swap p.1 p.2 i).castSucc) = 1 := by
  revert p
  decide

private theorem witness_test (e : Fin 4 ↪ Fin n) : test e (witness e) > 1 := by
  classical
  have he (i : Fin 4) : decode e (e i) = i.castSucc := (decode_eq e _ _).2 rfl
  have hs (p : Fin 4 × Fin 4) (i : Fin 4) :
      decode e (Equiv.swap (e p.1) (e p.2) (e i)) =
        (Equiv.swap p.1 p.2 i).castSucc := by
    simp [Equiv.swap_apply_def, e.injective.eq_iff, apply_ite e, he, apply_ite (decode e),
      apply_ite Fin.castSucc]
  have hz : score (fun i => i.castSucc) = 0 := by decide
  rw [witness, map_smul, map_sub, map_sum, test_point]
  simp only [Equiv.Perm.one_apply, he, hz, Int.cast_zero, sub_zero, smul_eq_mul]
  have hf : (∑ p ∈ pairs, test e (permPoint n (Equiv.swap (e p.1) (e p.2)))) =
      ∑ _p ∈ pairs, (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [test_point]
    simp [hs, score_one p hp]
  rw [hf]
  norm_num [pairs_card]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_286132_c2.main := by
  constructor
  · intro n M hM
    obtain ⟨w, hw, rfl⟩ := signed.mp hM
    exact eqs_weighted hw
  · intro n
    refine ⟨?_, small n⟩
    intro h
    by_contra hn
    have hn' : 4 ≤ n := by omega
    let e : Fin 4 ↪ Fin n := ⟨Fin.castLE hn', fun _ _ h => Fin.ext (congrArg (@Fin.val n) h)⟩
    exact (not_lt_of_ge (test_hull e _ (h _ (witness_span e) (witness_nonneg e)))) (witness_test e)
