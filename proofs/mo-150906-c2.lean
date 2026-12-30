import OMAStatements.S_mo_150906_c2

-- Upstream: lefttosolve statements/mo-150906-c2.lean (declaration OMA.S_mo_150906_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof with c = 3/4 (the route of chalu72's review #376278, own Lean). Let t = ⌊N/2⌋ and w(i) a
-- neighbour of i (connected, N ≥ 2). For every labelling the number of distinct local-maximum
-- values is at most (N - t) + #{i : label(i) ≤ t, label(w i) ≤ t}. The number F of labellings
-- with two given distinct vertices labelled ≤ t does not depend on the pair (relabel by a
-- permutation), and double counting over ordered pairs gives (N² - N)·F = N!·(t² - t). Summing,
-- the expectation is at most (N - t) + t(t - 1)/(N - 1) ≤ 3N/4.

namespace W50mo150906

open Finset OMA.S_mo_150906_c2

variable {N : ℕ}

lemma le_locMax (G : SimpleGraph (Fin N)) (σ : Equiv.Perm (Fin N)) (i j : Fin N)
    (h : j = i ∨ G.Adj i j) : (σ j).val + 1 ≤ localMaximum G σ i := by
  unfold localMaximum
  apply Finset.le_sup (f := fun j => (σ j).val + 1)
  simp [closedNeighborhood, h]

lemma locMax_le (G : SimpleGraph (Fin N)) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    localMaximum G σ i ≤ N := by
  unfold localMaximum
  apply Finset.sup_le
  intro j _
  have := (σ j).isLt
  omega

/-- Pointwise bound: at most `N - t` values exceed `t`, and a value `≤ t` attained at `i` forces
the labels of `i` and of its neighbour `w i` to be `≤ t`. -/
lemma pointwise (G : SimpleGraph (Fin N)) (w : Fin N → Fin N) (hw : ∀ i, G.Adj i (w i))
    (t : ℕ) (σ : Equiv.Perm (Fin N)) :
    localMaximaCard G σ ≤ (N - t) + #{i | (σ i).val < t ∧ (σ (w i)).val < t} := by
  classical
  unfold localMaximaCard
  rw [← card_filter_add_card_filter_not (s := localMaximaValues G σ) (p := fun v => v ≤ t)]
  have h1 : #{v ∈ localMaximaValues G σ | v ≤ t} ≤ #{i | (σ i).val < t ∧ (σ (w i)).val < t} := by
    calc _ ≤ #(({i | (σ i).val < t ∧ (σ (w i)).val < t} : Finset (Fin N)).image
              (localMaximum G σ)) := by
          apply card_le_card
          intro v hv
          rw [mem_filter] at hv
          obtain ⟨hvV, hvt⟩ := hv
          simp only [localMaximaValues, mem_image, mem_univ, true_and] at hvV
          obtain ⟨i, rfl⟩ := hvV
          rw [mem_image]
          refine ⟨i, ?_, rfl⟩
          rw [mem_filter]
          refine ⟨mem_univ _, ?_, ?_⟩
          · have := le_locMax G σ i i (Or.inl rfl); omega
          · have := le_locMax G σ i (w i) (Or.inr (hw i)); omega
      _ ≤ _ := card_image_le
  have h2 : #{v ∈ localMaximaValues G σ | ¬ v ≤ t} ≤ N - t := by
    calc _ ≤ #(Finset.Ioc t N) := by
          apply card_le_card
          intro v hv
          rw [mem_filter] at hv
          obtain ⟨hvV, hvt⟩ := hv
          simp only [localMaximaValues, mem_image, mem_univ, true_and] at hvV
          obtain ⟨i, rfl⟩ := hvV
          rw [mem_Ioc]
          exact ⟨by omega, locMax_le G σ i⟩
      _ = N - t := Nat.card_Ioc t N
  omega

/-- The number of labellings with both `i` and `j` labelled below `t`. -/
def cnt (t : ℕ) (i j : Fin N) : ℕ := #{σ : Equiv.Perm (Fin N) | (σ i).val < t ∧ (σ j).val < t}

lemma exists_perm (i j i' j' : Fin N) (h : i ≠ j) (h' : i' ≠ j') :
    ∃ τ : Equiv.Perm (Fin N), τ i' = i ∧ τ j' = j := by
  refine ⟨Equiv.swap j (Equiv.swap i i' j') * Equiv.swap i i', ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    apply Equiv.swap_apply_of_ne_of_ne h
    intro hc
    have := congrArg (Equiv.swap i i') hc
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    exact h' this
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]

lemma cnt_eq (t : ℕ) (i j i' j' : Fin N) (h : i ≠ j) (h' : i' ≠ j') :
    cnt t i j = cnt t i' j' := by
  obtain ⟨τ, h1, h2⟩ := exists_perm i j i' j' h h'
  have e1 : τ⁻¹ i = i' := by rw [← h1]; simp
  have e2 : τ⁻¹ j = j' := by rw [← h2]; simp
  unfold cnt
  apply Finset.card_bij (fun σ _ => σ * τ)
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    simp [Equiv.Perm.mul_apply, h1, h2, hσ]
  · intro a _ b _ hab
    exact mul_right_cancel hab
  · intro σ hσ
    refine ⟨σ * τ⁻¹, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    simp [Equiv.Perm.mul_apply, e1, e2, hσ]

lemma card_low (t : ℕ) (ht : t ≤ N) (σ : Equiv.Perm (Fin N)) :
    #{i | (σ i).val < t} = t := by
  have : ({i | (σ i).val < t} : Finset (Fin N)).map σ.toEmbedding =
      ({a | a.val < t} : Finset (Fin N)) := by
    ext a
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro ha; exact ⟨σ.symm a, by simpa using ha, by simp⟩
  rw [← card_map σ.toEmbedding, this, Fin.card_filter_val_lt]
  omega

/-- Double counting: summing `cnt` over ordered pairs of distinct vertices counts, for every
labelling, the ordered pairs of distinct vertices labelled below `t`. -/
lemma double_count (t : ℕ) (ht : t ≤ N) :
    ∑ p ∈ (univ : Finset (Fin N)).offDiag, cnt t p.1 p.2 = N.factorial * (t * t - t) := by
  classical
  unfold cnt
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  have : ∀ σ : Equiv.Perm (Fin N),
      (∑ p ∈ (univ : Finset (Fin N)).offDiag,
        if (σ p.1).val < t ∧ (σ p.2).val < t then 1 else 0) = t * t - t := by
    intro σ
    rw [← sum_filter, ← card_eq_sum_ones]
    have : ((univ : Finset (Fin N)).offDiag.filter
        (fun p => (σ p.1).val < t ∧ (σ p.2).val < t)) =
        ({i | (σ i).val < t} : Finset (Fin N)).offDiag := by
      ext p
      simp only [mem_filter, mem_offDiag, mem_univ, true_and]
      tauto
    rw [this, offDiag_card, card_low t ht σ]
  rw [sum_congr rfl (fun σ _ => this σ), sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, smul_eq_mul]

theorem bound (N : ℕ) (G : SimpleGraph (Fin N)) (hN : 2 ≤ N) (hG : G.Connected) :
    expectedLocalMaxima G ≤ (3 / 4 : ℝ) * (N : ℝ) := by
  classical
  -- a neighbour for every vertex
  have hw : ∀ i : Fin N, ∃ j, G.Adj i j := by
    intro i
    obtain ⟨k, hk⟩ : ∃ k : Fin N, k ≠ i :=
      ⟨if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
        split_ifs with h0 <;> intro hc <;> rw [← hc] at h0 <;> simp_all⟩
    obtain ⟨p⟩ := hG.preconnected i k
    cases p with
    | nil => exact absurd rfl hk
    | cons hadj _ => exact ⟨_, hadj⟩
  choose w hw using hw
  set t := N / 2 with ht
  have htN : t ≤ N := Nat.div_le_self N 2
  set F := cnt t (⟨0, by omega⟩ : Fin N) ⟨1, by omega⟩ with hF
  have hF' : ∀ i j : Fin N, i ≠ j → cnt t i j = F := fun i j h =>
    cnt_eq t i j _ _ h (by simp [Fin.ext_iff])
  -- (A) the sum of the counts
  have hA : ∑ σ : Equiv.Perm (Fin N), localMaximaCard G σ ≤ N.factorial * (N - t) + N * F := by
    calc _ ≤ ∑ σ : Equiv.Perm (Fin N), ((N - t) + #{i | (σ i).val < t ∧ (σ (w i)).val < t}) :=
          sum_le_sum (fun σ _ => pointwise G w hw t σ)
      _ = N.factorial * (N - t) + ∑ i : Fin N, cnt t i (w i) := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
            smul_eq_mul]
          congr 1
          unfold cnt
          simp only [card_eq_sum_ones, sum_filter]
          exact sum_comm
      _ = N.factorial * (N - t) + N * F := by
          rw [sum_congr rfl (fun i _ => hF' i (w i) (G.ne_of_adj (hw i))), sum_const, card_univ,
            Fintype.card_fin, smul_eq_mul]
  -- (B) the value of `F`
  have hB : (N * N - N) * F = N.factorial * (t * t - t) := by
    rw [← double_count t htN, sum_const_nat (fun p hp => hF' p.1 p.2 (mem_offDiag.1 hp).2.2),
      offDiag_card, card_univ, Fintype.card_fin]
  -- arithmetic
  have key : 4 * (N.factorial * (N - t) + N * F) ≤ 3 * N * N.factorial := by
    set P := N.factorial
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' N
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have e1 : t = m + 1 := by omega
      rw [e1] at hB ⊢
      have e2 : N - (m + 1) = m + 1 := by omega
      have e3 : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
        rw [Nat.sub_eq_of_eq_add]; ring
      have e4 : N * N - N = (2 * m + 2) * (2 * m + 1) := by
        rw [hk, Nat.sub_eq_of_eq_add]; ring
      rw [e2]
      rw [e3, e4] at hB
      rw [hk]
      have : (2 * m + 1) * (8 * (m + 1) * F) ≤ (2 * m + 1) * (2 * (m + 1) * P) := by
        nlinarith [Nat.zero_le (P * m), Nat.zero_le P]
      have := Nat.le_of_mul_le_mul_left this (by omega : 0 < 2 * m + 1)
      nlinarith
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have e1 : t = m + 1 := by omega
      rw [e1] at hB ⊢
      have e2 : N - (m + 1) = m + 2 := by omega
      have e3 : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
        rw [Nat.sub_eq_of_eq_add]; ring
      have e4 : N * N - N = (2 * m + 3) * (2 * m + 2) := by
        rw [hk, Nat.sub_eq_of_eq_add]; ring
      rw [e2]
      rw [e3, e4] at hB
      rw [hk]
      have : (2 * m + 2) * (4 * (2 * m + 3) * F) ≤ (2 * m + 2) * (2 * m * P + P) := by
        nlinarith [Nat.zero_le (P * m), Nat.zero_le P]
      have := Nat.le_of_mul_le_mul_left this (by omega : 0 < 2 * m + 2)
      nlinarith
  have hP : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold expectedLocalMaxima
  rw [div_le_iff₀ hP, Fintype.card_perm, Fintype.card_fin]
  have hA' : ((∑ σ : Equiv.Perm (Fin N), localMaximaCard G σ : ℕ) : ℝ) * 4 ≤
      3 * (N : ℝ) * (N.factorial : ℝ) := by
    have := le_trans (Nat.mul_le_mul_left 4 hA) key
    exact_mod_cast (by linarith : (∑ σ : Equiv.Perm (Fin N), localMaximaCard G σ) * 4 ≤
      3 * N * N.factorial)
  push_cast at hA'
  linarith

end W50mo150906

theorem OMA.solution : type_of% @OMA.S_mo_150906_c2.main :=
  ⟨3 / 4, by norm_num, by norm_num, fun N G hN hG => W50mo150906.bound N G hN hG⟩

