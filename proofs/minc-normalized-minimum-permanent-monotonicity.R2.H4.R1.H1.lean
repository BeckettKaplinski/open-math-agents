import OMAReductions.R_minc_normalized_minimum_permanent_monotonicity_R2_H4_R1

/-!
Between two nested regular boards with consecutive degrees, the
difference is exactly one perfect matching. The matchings surviving
deletion are precisely its neighbours in the disjointness graph.
Credit: @iKzN
-/

open Finset OMA.S_minc_normalized_minimum_permanent_monotonicity

private lemma unit_sum {n : ℕ} (f : Fin n → ℕ) (h : ∑ i, f i = 1) :
    ∃ i, f i = 1 ∧ ∀ j, j ≠ i → f j = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra! no
    simp [no] at h
  have eq := sum_erase_add univ f (mem_univ i)
  rw [h] at eq
  have z : ∑ j ∈ univ.erase i, f j = 0 := by omega
  refine ⟨i,by omega,fun j hj => ?_⟩
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z j
    (mem_erase.mpr ⟨hj,mem_univ _⟩)

private lemma delta {n k : ℕ} {D E : Matrix (Fin n) (Fin n) ℕ}
    (hd : D ∈ regular n (k+2)) (he : E ∈ regular n (k+1))
    (le : ∀ i j, E i j ≤ D i j) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i j, E i j + (if i = τ j then 1 else 0) = D i j := by
  let Z := fun i j => D i j - E i j
  have split (i j) : Z i j + E i j = D i j := Nat.sub_add_cancel (le i j)
  have col (j) : ∑ i, Z i j = 1 := by
    have e : (∑ i, Z i j) + ∑ i, E i j = ∑ i, D i j := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => split i j
    rw [hd.2.2, he.2.2] at e
    omega
  choose f hf ho using fun j => unit_sum (fun i => Z i j) (col j)
  have inj : Function.Injective f := by
    intro x y heq
    have row : ∑ j, Z (f x) j = 1 := by
      have e : (∑ j, Z (f x) j) + ∑ j, E (f x) j = ∑ j, D (f x) j := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => split _ j
      rw [hd.2.1, he.2.1] at e
      omega
    obtain ⟨a,_,zero⟩ := unit_sum _ row
    have e1 : x = a := by
      by_contra h
      exact one_ne_zero ((hf x).symm.trans (zero x h))
    have e2 : y = a := by
      by_contra h
      have := zero y h
      rw [heq,hf] at this
      contradiction
    exact e1.trans e2.symm
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun i j => ?_⟩
  change E i j + (if i = f j then 1 else 0) = D i j
  rw [add_comm, ← split i j]
  by_cases h : i = f j
  · simp [h,hf]
  · simp [h,ho j i h]

private lemma count_matchings {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (h : ∀ i j, A i j ≤ 1) :
    A.permanent = (univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ j, A (σ j) j = 1)).card := by
  rw [Matrix.permanent, card_filter]
  refine sum_congr rfl fun σ _ => ?_
  have eq (j) : A (σ j) j = if A (σ j) j = 1 then 1 else 0 := by
    have := h (σ j) j
    split <;> omega
  calc
    _ = ∏ j, (if A (σ j) j = 1 then 1 else 0 : ℕ) := prod_congr rfl fun j _ => eq j
    _ = _ := by simp [prod_boole]

private lemma erase_count {n k : ℕ} {D E : Matrix (Fin n) (Fin n) ℕ}
    (hd : D ∈ regular n (k+2)) (τ : Equiv.Perm (Fin n))
    (diff : ∀ i j, E i j + (if i = τ j then 1 else 0) = D i j) :
    E.permanent = ((univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ j, D (σ j) j = 1)).filter
      (fun σ => ∀ j, σ j ≠ τ j)).card := by
  have le (i j) : E i j ≤ 1 := by
    have := diff i j
    have := hd.1 i j
    omega
  rw [count_matchings E le]
  apply congrArg Finset.card
  ext σ
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hs
    have ne (j) : σ j ≠ τ j := by
      intro eq
      have e := diff (σ j) j
      rw [hs, if_pos eq] at e
      have := hd.1 (σ j) j
      omega
    exact ⟨fun j => by simpa [ne j,hs] using (diff (σ j) j).symm, ne⟩
  · rintro ⟨hs,hx⟩ j
    simpa [hx j,hs] using diff (σ j) j

theorem OMA.solution : OMA.R_minc_normalized_minimum_permanent_monotonicity_R2_H4_R1.H1 := by
  intro n k D hd F d a
  constructor
  · rintro ⟨E,he,le,rfl⟩
    obtain ⟨τ,hτ⟩ := delta hd he le
    refine ⟨τ, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩, (erase_count hd τ hτ).symm⟩
    have e := hτ (τ j) j
    rw [if_pos rfl] at e
    have := hd.1 (τ j) j
    omega
  · rintro ⟨τ,hτ,rfl⟩
    have ht := (mem_filter.mp hτ).2
    let E : Matrix (Fin n) (Fin n) ℕ :=
      Matrix.of fun i j => if i = τ j then 0 else D i j
    have diff (i j) : E i j + (if i = τ j then 1 else 0) = D i j := by
      simp only [E, Matrix.of_apply]
      split
      · next h => simp [h, ht]
      · simp
    have le (i j) : E i j ≤ D i j := (diff i j) ▸ Nat.le_add_right _ _
    refine ⟨E, ⟨fun i j => (le i j).trans (hd.1 i j),?_,?_⟩,le,erase_count hd τ diff⟩
    · intro i
      have row := sum_congr (s₁ := univ) rfl (fun j _ => diff i j)
      simp only [sum_add_distrib, ← Equiv.symm_apply_eq, Fintype.sum_ite_eq, hd.2.1] at row
      omega
    · intro j
      have col := sum_congr (s₁ := univ) rfl (fun i _ => diff i j)
      simp only [sum_add_distrib, Fintype.sum_ite_eq', hd.2.2] at col
      omega
