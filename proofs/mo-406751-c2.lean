import OMAStatements.S_mo_406751_c2

open Finset OMA.S_mo_406751_c2

namespace SubdistributionProof

variable {m r : ℕ} {A : Type} [Fintype A] [DecidableEq A]

private theorem checked (D : Table m r A) (S : Finset (Fin m)) :
    check D S = true ↔ solution D S := by
  have hs : S.card < m ↔ S ≠ univ := by simpa using card_lt_iff_ne_univ S
  rw [check, decide_eq_true_iff, card_pos, hs]
  simp only [tests, forall_mem_image]
  simp [solution, balanced]

private theorem candidate (D : Table m r A) (S : Finset (Fin m)) :
    S ∈ candidates D ↔ solution D S := by
  simp [candidates, checked]

private theorem listed (D : Table m r A) (S : Finset (Fin m)) :
    S ∈ enumerate D ↔ minimal D S := by
  simp only [enumerate, mem_filter, candidate, minimal]
  exact and_congr_right fun _ =>
    ⟨fun h T hsub ht => h T ht hsub, fun h T ht hsub => h T hsub ht⟩

private theorem found (D : Table m r A) :
    (enumerate D).Nonempty ↔ ∃ S, solution D S := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨S, ((listed D S).mp hS).1⟩
  · rintro ⟨S, hS⟩
    obtain ⟨T, ht, least⟩ := exists_min_image (candidates D) Finset.card
      ⟨S, (candidate D S).mpr hS⟩
    exact ⟨T, (listed D T).mpr ⟨(candidate D T).mp ht, fun U hu h =>
      (card_lt_card hu).not_ge (least U ((candidate D U).mpr h))⟩⟩

variable {H : Fin r → Finset (Fin m)} {S : Finset (Fin m)}

private theorem ones (H : Fin r → Finset (Fin m)) (S : Finset (Fin m)) (i : Fin r) :
    ∑ j ∈ S, coeff (reduce H) i true j = (S ∩ H i).card := by
  simp [coeff, reduce]

private theorem zeros (H : Fin r → Finset (Fin m)) (S : Finset (Fin m)) (i : Fin r) :
    (∑ j ∈ S, coeff (reduce H) i false j) + (S ∩ H i).card = S.card := by
  rw [← ones H S i, ← sum_add_distrib]
  calc
    _ = ∑ _j ∈ S, (1 : ℕ) := by
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ H i <;> simp [coeff, reduce, hj]
    _ = _ := by simp

private theorem uniform :
    balanced (reduce H) S ↔ ∀ i k, (S ∩ H i).card = (S ∩ H k).card := by
  constructor
  · intro h i k
    simpa only [ones] using h i k true
  · intro h i k a
    cases a with
    | true => simpa only [ones] using h i k
    | false =>
      have hi := zeros H S i
      have hk := zeros H S k
      have he := h i k
      omega

private theorem hit (hc : cubic H) (hs : S.Nonempty) :
    ∃ i, 0 < (S ∩ H i).card := by
  obtain ⟨j, hj⟩ := hs
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (univ.filter fun i => j ∈ H i).card by
    rw [hc.2.2 j]; decide)
  exact ⟨i, card_pos.mpr ⟨j, mem_inter.mpr ⟨hj, (mem_filter.mp hi).2⟩⟩⟩

private theorem splitCount (hc : cubic H) (S : Finset (Fin m)) (i : Fin r) :
    (Sᶜ ∩ H i).card + (S ∩ H i).card = 3 := by
  have h : Sᶜ ∩ H i = H i \ S := by ext; simp [and_comm]
  rw [h, inter_comm S, card_sdiff_add_card_inter, hc.2.1]

private theorem extract (hc : cubic H) (hs : solution (reduce H) S) :
    matching H S ∨ matching H Sᶜ := by
  obtain ⟨i, hi⟩ := hit hc hs.1
  have hn : Sᶜ.Nonempty := by simpa [nonempty_iff_ne_empty] using hs.2.1
  obtain ⟨k, hk⟩ := hit hc hn
  have eqs := uniform.mp hs.2.2
  have e := eqs i k
  have sk := splitCount hc S k
  by_cases h : (S ∩ H i).card = 1
  · exact Or.inl fun j => (eqs j i).trans h
  · right
    intro j
    have ej := eqs j i
    have sj := splitCount hc S j
    omega

private theorem liftMatching (hc : cubic H) (hs : matching H S) :
    solution (reduce H) S := by
  have h := hs ⟨0, hc.1⟩
  refine ⟨?_, ?_, uniform.mpr fun i k => (hs i).trans (hs k).symm⟩
  · obtain ⟨j, hj⟩ := card_pos.mp (h.symm ▸ Nat.one_pos : 0 < (S ∩ H ⟨0, hc.1⟩).card)
    exact ⟨j, (mem_inter.mp hj).1⟩
  · intro he
    rw [he, univ_inter, hc.2.1] at h
    contradiction

-- 每行标记一对互不相交的列，每对任选一列得到一个极小解。
private theorem many (n : ℕ) (hn : 0 < n) :
    ∃ D : Table (n * 2) n Bool,
      valid D ∧ (∀ j, D.len j = 1) ∧ 2 ^ n ≤ (enumerate D).card := by
  let e : Fin n × Fin 2 ≃ Fin (n * 2) := finProdFinEquiv
  let P (i : Fin n) := univ.filter fun j => (e.symm j).1 = i
  let pick (f : Fin n → Fin 2) := univ.filter fun j => (e.symm j).2 = f (e.symm j).1
  have pair (i : Fin n) : P i = {e (i, 0), e (i, 1)} := by
    ext j
    obtain ⟨⟨k,b⟩, rfl⟩ := e.surjective j
    fin_cases b <;> simp [P]
  have single (f : Fin n → Fin 2) (i : Fin n) :
      pick f ∩ P i = {e (i, f i)} := by
    ext j
    obtain ⟨⟨k,b⟩, rfl⟩ := e.surjective j
    simp [pick, P, and_comm]
    grind
  refine ⟨reduce P, ⟨fun _ => Nat.one_pos, uniform.mpr ?_⟩, fun _ => rfl, ?_⟩
  · intro i k
    simp [pair]
  have good (f : Fin n → Fin 2) : pick f ∈ enumerate (reduce P) := by
    apply (listed _ _).mpr
    let i : Fin n := ⟨0, hn⟩
    refine ⟨⟨⟨e (i, f i), by simp [pick]⟩, ?_, uniform.mpr ?_⟩, ?_⟩
    · intro he
      have hh := single f i
      rw [he, univ_inter, pair] at hh
      have hc := congrArg Finset.card hh
      simp at hc
    · intro j k
      simp [single]
    · intro T hT ht
      obtain ⟨x, hx⟩ := ht.1
      have pos : 0 < (T ∩ P (e.symm x).1).card :=
        card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, by simp [P]⟩⟩
      apply hT.2
      intro y hy
      let k := (e.symm y).1
      rw [uniform.mp ht.2.2 _ k] at pos
      obtain ⟨z, hz⟩ := card_pos.mp pos
      have uniq (w) (hw : w ∈ pick f) (hp : w ∈ P k) : w = e (k, f k) :=
        mem_singleton.mp (single f k ▸ (mem_inter.mpr ⟨hw, hp⟩ : w ∈ pick f ∩ P k))
      obtain ⟨hzt, hzp⟩ := mem_inter.mp hz
      have yz := (uniq y hy (by simp [P, k])).trans (uniq z (hT.1 hzt) hzp).symm
      exact yz.symm ▸ hzt
  have inj : Function.Injective pick := by
    intro f g he
    funext i
    have hh : e (i, f i) ∈ pick g := he ▸ (show e (i, f i) ∈ pick f by simp [pick])
    simpa [pick] using hh
  have bound := card_le_card (show univ.image pick ⊆ enumerate (reduce P) by
    intro S hS
    obtain ⟨f, _, rfl⟩ := mem_image.mp hS
    exact good f)
  rw [card_image_of_injective _ inj] at bound
  simpa [Fintype.card_fun] using bound

end SubdistributionProof

open SubdistributionProof

theorem OMA.solution : type_of% @OMA.S_mo_406751_c2.main := by
  constructor
  · intro m r A _ _ D _
    refine ⟨?_, checked D, listed D, found D⟩
    unfold tests
    exact card_image_le.trans (by simp)
  constructor
  · intro m r H hc
    have iffSol : (∃ S, matching H S) ↔ ∃ S, OMA.S_mo_406751_c2.solution (reduce H) S := by
      constructor
      · rintro ⟨S, hs⟩
        exact ⟨S, liftMatching hc hs⟩
      · rintro ⟨S, hs⟩
        rcases extract hc hs with h | h
        · exact ⟨S, h⟩
        · exact ⟨Sᶜ, h⟩
    refine ⟨⟨fun _ => Nat.one_pos, uniform.mpr ?_⟩, fun _ => extract hc,
      iffSol, iffSol.trans (found _).symm⟩
    intro i k
    simp [hc.2.1]
  · exact many
