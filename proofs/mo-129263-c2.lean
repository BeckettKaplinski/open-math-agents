import OMAStatements.S_mo_129263_c2

namespace OMA.S_mo_129263_c2
open Finset
open scoped Classical

variable {n s : ℕ}

private theorem witness (x : Sample n) :
    bad s x ↔ ∃ c ∈ covers n s, ∀ i, allows c i (x i) := by
  constructor
  · rintro ⟨I, hi, ha, hb, hd⟩
    refine ⟨⟨I, I.image (fun i => (x i).1),
      I.image (fun i => ((x i).1.1, (x i).2)),
      I.image (fun i => ((x i).1.2, (x i).2))⟩,
      mem_filter.mpr ⟨mem_univ _, hi, ha, hb, hd⟩, ?_⟩
    intro i h
    exact ⟨mem_image_of_mem _ h, mem_image_of_mem _ h, mem_image_of_mem _ h⟩
  · rintro ⟨c, hc, h⟩
    obtain ⟨_, hi, ha, hb, hd⟩ := mem_filter.mp hc
    refine ⟨c.indices, hi, le_trans (card_le_card ?_) ha,
      le_trans (card_le_card ?_) hb, le_trans (card_le_card ?_) hd⟩
    · exact image_subset_iff.mpr fun i he => (h i he).1
    · exact image_subset_iff.mpr fun i he => (h i he).2.1
    · exact image_subset_iff.mpr fun i he => (h i he).2.2

private noncomputable def bit (p : Prop) : ℚ := if p then 1 else 0

private theorem sumBit {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
    ((univ.filter p).card : ℚ) = ∑ a, bit (p a) := by
  rw [← sum_boole p]
  apply sum_congr rfl
  intro a _
  by_cases h : p a <;> simp [bit, h]

private theorem bits {A : Type} (U : Finset A) (p : A → Prop) :
    ∏ a ∈ U, bit (p a) = bit (∀ a ∈ U, p a) := by
  by_cases h : ∀ a ∈ U, p a
  · rw [show bit (∀ a ∈ U, p a) = 1 by exact if_pos h]
    exact prod_eq_one fun a ha => by simp [bit, h a ha]
  · rw [show bit (∀ a ∈ U, p a) = 0 by simp [bit, h]]
    push Not at h
    obtain ⟨a, ha, hn⟩ := h
    exact prod_eq_zero ha (by simp [bit, hn])

private noncomputable def hit (x : Sample n) (c : Cover n) : Prop :=
  ∀ i, allows c i (x i)

private theorem expansion (x : Sample n) :
    bit (¬ bad s x) = ∑ T ∈ (covers n s).powerset,
      (-1 : ℚ)^T.card * bit (∀ c ∈ T, hit x c) := by
  have h : (¬ bad s x) ↔ ∀ c ∈ covers n s, ¬ hit x c := by
    simp only [witness, hit, not_exists, not_and]
  rw [h, ← bits]
  have e : ∀ c, bit (¬ hit x c) = 1 + (-1) * bit (hit x c) := by
    intro c
    by_cases hc : hit x c <;> simp [bit, hc]
  simp_rw [e]
  rw [prod_one_add]
  apply sum_congr rfl
  intro T _
  rw [prod_mul_distrib, prod_const, bits]

private theorem factor (T : Finset (Cover n)) :
    ∑ x : Sample n, bit (∀ c ∈ T, hit x c) =
      ∏ i : Fin (n^2), (cells T i : ℚ) := by
  let f := fun (i : Fin (n^2)) (p : Point n) => bit (∀ c ∈ T, allows c i p)
  have h (i : Fin (n^2)) : (cells T i : ℚ) = ∑ p, f i p := by
    exact sumBit (fun p : Point n => ∀ c ∈ T, allows c i p)
  simp_rw [h]
  rw [Fintype.prod_sum f]
  apply sum_congr rfl
  intro x _
  unfold f
  rw [bits]
  congr 1
  simp only [mem_univ, forall_const, hit]
  exact propext ⟨fun h i c hc => h c hc i, fun h c hc i => h i c hc⟩

private theorem count (n s : ℕ) :
    ((univ.filter fun x : Sample n => ¬ bad s x).card : ℚ) =
      ∑ T ∈ (covers n s).powerset, (-1 : ℚ)^T.card *
        ∏ i : Fin (n^2), (cells T i : ℚ) := by
  calc
    _ = ∑ x : Sample n, bit (¬ bad s x) := sumBit (fun x : Sample n => ¬ bad s x)
    _ = _ := by
      simp_rw [expansion]
      rw [sum_comm]
      apply sum_congr rfl
      intro T _
      rw [← mul_sum, factor]

private theorem positive (hn : 0 < n) (hs : 0 < s) :
    0 < (univ.filter fun x : Sample n => ¬ bad s x).card := by
  let e : Fin (n^2) ≃ Face n :=
    (finCongr (pow_two n)).trans finProdFinEquiv.symm
  let x : Sample n := fun i => (e i, ⟨0, hn⟩)
  refine card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  rintro ⟨I, hi, ha, _⟩
  change (I.image e).card ≤ s / 2 at ha
  rw [card_image_of_injective I e.injective, hi] at ha
  omega

end OMA.S_mo_129263_c2

open OMA.S_mo_129263_c2 Finset

theorem OMA.solution : type_of% @OMA.S_mo_129263_c2.main := by
  classical
  intro n s α hn hα _ he
  have hs : 0 < s := by
    have h : (0 : ℝ) < s := he.symm ▸ (by positivity : 0 < α * (n : ℝ)^2)
    exact_mod_cast h
  have hd : (Fintype.card (Sample n) : ℚ) = (n : ℚ)^(3 * n^2) := by
    simp only [Sample, Point, Face, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, pow_mul]
    ring
  have ht := card_filter_add_card_filter_not (s := univ) (bad (n := n) s)
  rw [card_univ] at ht
  have ht' := congrArg (fun t : ℕ => (t : ℚ)) ht
  rw [Nat.cast_add, hd] at ht'
  have hpos : (0 : ℚ) < (n : ℚ)^(3 * n^2) := by positivity
  unfold probability bound
  rw [← OMA.S_mo_129263_c2.count, hd]
  constructor
  · rw [eq_sub_iff_add_eq, ← add_div, ht', div_self hpos.ne']
  · exact sub_lt_self _ (div_pos (by exact_mod_cast OMA.S_mo_129263_c2.positive hn hs) hpos)
