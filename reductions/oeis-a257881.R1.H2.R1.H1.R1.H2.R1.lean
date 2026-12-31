import OMAReductions.R_oeis_a257881_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @kumagi
namespace OMA.R_oeis_a257881_R1_H2_R1_H1_R1_H2_R1
open OMA.S_oeis_a257881 Finset
open scoped Classical

/-- A comparison valid for every injective path. F is a set of
marked visits. A counts marked visits with a translate anywhere
in the prefix, B only those with an earlier translate. T counts
strict peaks or valleys in the clock readings on z-spaced triples. -/
def H1 : Prop := ∀ (X : ℕ → ℤ), Function.Injective X →
    ∀ (c : ℕ → ℕ), Monotone c → ∀ (N : ℕ) (F : Finset ℕ), F ⊆ range N → ∀ z : ℤ,
    let B := F.filter fun j => ∃ i ≤ j, X i = X j + z
    let A := F.filter fun j => ∃ i < N, X i = X j + z
    let T := fun R : ℕ → ℕ → Prop => F.filter fun j =>
      (∃ i ∈ F, X i + z = X j ∧ R (c i) (c j)) ∧
      (∃ l < N, X l = X j + z ∧ R (c l) (c j))
    let t := max (T (· < ·)).card (T (· > ·)).card
    t ≤ B.card ∧ B.card + t ≤ A.card

/-- Only the occupied positions and marked positions in each
16-step block enter this hypothesis. No order within a block
and no direction of comparison between the two outer visits. -/
def H2 : Prop := ∀ d z : ℤ, 0 ≤ d → 0 < z → ∃ K : ℕ, ∀ N ≥ K,
    let X := x 0 d
    let F := (range N).filter fun j => 0 < y 0 d (j+1)
    let c := fun i : ℕ => i / 16
    let A := F.filter fun j => ∃ i < N, X i = X j + z
    let T := fun R : ℕ → ℕ → Prop => F.filter fun j =>
      (∃ i ∈ F, X i + z = X j ∧ R (c i) (c j)) ∧
      (∃ l < N, X l = X j + z ∧ R (c l) (c j))
    let t := max (T (· < ·)).card (T (· > ·)).card
    100 * A.card ≤ 48*N + 100*t

lemma shift_card {X : ℕ → ℤ} (hx : Function.Injective X)
    {D E : Finset ℕ} (z : ℤ) (h : ∀ j ∈ D, ∃ i ∈ E, X i + z = X j) :
    D.card ≤ E.card := by
  have inj : Function.Injective fun i => X i + z :=
    fun _ _ he => hx (add_right_cancel he)
  have sub : D.image X ⊆ E.image (fun i => X i + z) := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr (h j hj)
  simpa only [card_image_of_injective _ hx, card_image_of_injective _ inj] using
    card_le_card sub

theorem turns : H1 := by
  intro X hx c hc N F hf z B A T t
  have early {i j : ℕ} (h : c i < c j) : i < j := lt_of_not_ge fun h' => h.not_ge (hc h')
  have inside {j : ℕ} (hj : j ∈ F) : j < N := mem_range.mp (hf hj)
  have past {i j : ℕ} (hj : j ∈ F) (he : X i = X j + z) (h : c i < c j) : j ∈ B :=
    mem_filter.mpr ⟨hj, i, (early h).le, he⟩
  have future {i j : ℕ} (hj : j ∈ F) (hi : i < N) (he : X i = X j + z)
      (h : c j < c i) : j ∈ A \ B := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hj,i,hi,he⟩,fun h' => ?_⟩
    obtain ⟨l,hl,el⟩ := (mem_filter.mp h').2
    exact (early h).not_ge ((hx (he.trans el.symm)) ▸ hl)
  have sub : B ⊆ A := by
    intro j hj
    obtain ⟨hj,i,hi,he⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,i,hi.trans_lt (inside hj),he⟩
  have mt (R : ℕ → ℕ → Prop) {j : ℕ} (h : j ∈ T R) :
      j ∈ F ∧ (∃ i ∈ F, X i + z = X j ∧ R (c i) (c j)) ∧
      (∃ l < N, X l = X j + z ∧ R (c l) (c j)) := mem_filter.mp h
  have pb : T (· < ·) ⊆ B := by
    intro j hj
    obtain ⟨hm,_,i,_,he,hc'⟩ := mt (· < ·) hj
    exact past hm he hc'
  have vg : T (· > ·) ⊆ A \ B := by
    intro j hj
    obtain ⟨hm,_,i,hi,he,hc'⟩ := mt (· > ·) hj
    exact future hm hi he hc'
  have pg : (T (· < ·)).card ≤ (A \ B).card := by
    apply shift_card hx z
    intro j hj
    obtain ⟨hm,⟨i,hi,he,hc'⟩,_⟩ := mt (· < ·) hj
    exact ⟨i,future hi (inside hm) he.symm hc',he⟩
  have vb : (T (· > ·)).card ≤ B.card := by
    apply shift_card hx z
    intro j hj
    obtain ⟨_,⟨i,hi,he,hc'⟩,_⟩ := mt (· > ·) hj
    exact ⟨i,past hi he.symm hc',he⟩
  have ht : t ≤ (A \ B).card := max_le pg (card_le_card vg)
  refine ⟨max_le (card_le_card pb) vb,?_⟩
  have he := card_sdiff_add_card_eq_card sub
  omega

-- The private Rule 1 lemmas below (through step_choice) are from
-- @mythintios, reductions/oeis-a257881.R1.lean, PR 167597.
private theorem step_rule (A D : List ℤ) :
    step A D ∉ D ∧ A.headD 0 + step A D ∉ A ∧
    (step A D < 0 ∧ 1 ≤ A.headD 0 + step A D ∧
      (∀ h : ℤ, 1 ≤ A.headD 0 + h → h < 0 → h ∉ D →
        A.headD 0 + h ∉ A → h ≤ step A D) ∨
     0 < step A D ∧
      (∀ h : ℤ, 1 ≤ A.headD 0 + h → h < 0 → h ∉ D → A.headD 0 + h ∈ A) ∧
      (∀ h : ℤ, 0 < h → h ∉ D → A.headD 0 + h ∉ A → step A D ≤ h)) := by
  classical
  unfold step
  split
  next hex =>
    let S : Set ℤ := {h | 1 - A.headD 0 ≤ h ∧ h < 0 ∧ h ∉ D ∧ A.headD 0 + h ∉ A}
    have hn : S.Nonempty := hex
    have hb : BddAbove S := ⟨0, fun _ h => le_of_lt h.2.1⟩
    have hs := Int.csSup_mem hn hb
    exact ⟨hs.2.2.1, hs.2.2.2, Or.inl ⟨hs.2.1, by linarith [hs.1],
      fun h h₁ h₂ h₃ h₄ => le_csSup hb ⟨by linarith, h₂, h₃, h₄⟩⟩⟩
  next hex =>
    let S : Set ℤ := {h | 0 < h ∧ h ∉ D ∧ A.headD 0 + h ∉ A}
    have hb : BddBelow S := ⟨0, fun _ h => le_of_lt h.1⟩
    have hfinite : {z : ℤ | z ∈ A ++ D}.Finite := by
      convert (A ++ D).toFinset.finite_toSet using 1
      ext z
      exact List.mem_toFinset.symm
    obtain ⟨K, hK⟩ := hfinite.bddAbove
    let h := max 0 (max K (K - A.headD 0)) + 1
    have hpos : 0 < h := by dsimp [h]; omega
    have hlarge : K < h ∧ K < A.headD 0 + h := by dsimp [h]; omega
    have hn : S.Nonempty := ⟨h, hpos,
      fun hm => (not_le_of_gt hlarge.1) (hK (show h ∈ A ++ D from List.mem_append_right _ hm)),
      fun hm => (not_le_of_gt hlarge.2) (hK (show _ ∈ A ++ D from List.mem_append_left _ hm))⟩
    have hs := Int.csInf_mem hn hb
    refine ⟨hs.2.1, hs.2.2, Or.inr ⟨hs.1, ?_, fun h h₁ h₂ h₃ => csInf_le hb ⟨h₁, h₂, h₃⟩⟩⟩
    intro h h₁ h₂ h₃
    by_contra h₄
    exact hex ⟨h, by linarith, h₂, h₃, h₄⟩

private theorem x_history (a d z : ℤ) (n : ℕ) :
    z ∈ (state a d n).1 ↔ ∃ i ≤ n, x a d i = z := by
  induction n with
  | zero => simp [state, x, eq_comm]
  | succ n ih =>
    change z ∈ x a d (n + 1) :: (state a d n).1 ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases eq_or_lt_of_le hi with rfl | hi
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, by omega, h⟩

private theorem y_history (a d z : ℤ) (n : ℕ) :
    z ∈ (state a d n).2 ↔ ∃ i ≤ n, y a d i = z := by
  induction n with
  | zero => simp [state, y, eq_comm]
  | succ n ih =>
    change z ∈ y a d (n + 1) :: (state a d n).2 ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases eq_or_lt_of_le hi with rfl | hi
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, by omega, h⟩

private theorem x_injective (a d : ℤ) : Function.Injective (x a d) := by
  apply Function.Injective.of_lt_imp_ne
  intro i j hij heq
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h := (step_rule (state a d j).1 (state a d j).2).2.1
  apply h
  exact (x_history a d _ j).2 ⟨i, by omega, heq⟩

private theorem y_injective (a d : ℤ) : Function.Injective (y a d) := by
  apply Function.Injective.of_lt_imp_ne
  intro i j hij heq
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h := (step_rule (state a d j).1 (state a d j).2).1
  apply h
  exact (y_history a d _ j).2 ⟨i, by omega, heq⟩

private theorem step_choice (a d : ℤ) (n : ℕ) :
    (y a d (n + 1) < 0 ∧ 1 ≤ x a d (n + 1) ∧
      (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → (∀ i ≤ n, y a d i ≠ h) →
        (∀ i ≤ n, x a d i ≠ x a d n + h) → h ≤ y a d (n + 1))) ∨
    (0 < y a d (n + 1) ∧
      (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → (∀ i ≤ n, y a d i ≠ h) →
        ∃ i ≤ n, x a d i = x a d n + h) ∧
      (∀ h : ℤ, 0 < h → (∀ i ≤ n, y a d i ≠ h) →
        (∀ i ≤ n, x a d i ≠ x a d n + h) → y a d (n + 1) ≤ h)) := by
  classical
  have h :
      (y a d (n + 1) < 0 ∧ 1 ≤ x a d (n + 1) ∧
        (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → h ∉ (state a d n).2 →
          x a d n + h ∉ (state a d n).1 → h ≤ y a d (n + 1))) ∨
      (0 < y a d (n + 1) ∧
        (∀ h : ℤ, 1 ≤ x a d n + h → h < 0 → h ∉ (state a d n).2 →
          x a d n + h ∈ (state a d n).1) ∧
        (∀ h : ℤ, 0 < h → h ∉ (state a d n).2 →
          x a d n + h ∉ (state a d n).1 → y a d (n + 1) ≤ h)) :=
    (step_rule (state a d n).1 (state a d n).2).2.2
  simpa only [x_history, y_history, not_exists, not_and] using h

/-- A finite certificate of occurrence, for arbitrary starting data.
A missing positive step limits the number of turns plus translates
absent at the end of a prefix, even for coarsened visit times. -/
theorem certificate (a d z : ℤ) (hz : 0 < z) (N : ℕ) (c : ℕ → ℕ) (hc : Monotone c) :
    let X := x a d
    let F := (range N).filter fun j => 0 < y a d (j+1)
    let A := F.filter fun j => ∃ i < N, X i = X j + z
    let T := fun R : ℕ → ℕ → Prop => F.filter fun j =>
      (∃ i ∈ F, X i + z = X j ∧ R (c i) (c j)) ∧
      (∃ l < N, X l = X j + z ∧ R (c l) (c j))
    let t := max (T (· < ·)).card (T (· > ·)).card
    z ≤ (F.card:ℤ) - A.card + t → ∃ i ≤ N, y a d i = z := by
  intro X F A T t he
  by_contra! absent
  let B := F.filter fun j => ∃ i ≤ j, X i = X j + z
  have hf : F ⊆ range N := filter_subset _ _
  have upper : B.card + t ≤ A.card :=
    (turns X (x_injective a d) c hc N F hf z).2
  have cap : (F \ B).card ≤ (Ioo (0:ℤ) z).card := by
    apply card_le_card_of_injOn (fun j => y a d (j+1))
    · intro j hj
      obtain ⟨h,g⟩ := mem_sdiff.mp hj
      obtain ⟨hi,hpos⟩ := mem_filter.mp h
      have hn := mem_range.mp hi
      have free (i : ℕ) (hij : i ≤ j) : x a d i ≠ x a d j + z :=
        fun e => g (mem_filter.mpr ⟨h,i,hij,e⟩)
      rcases step_choice a d j with neg|pos
      · exact (neg.1.not_ge hpos.le).elim
      have bound := pos.2.2 z hz (fun i hij => absent i (by omega)) free
      have ne := absent (j+1) hn
      exact mem_Ioo.mpr ⟨hpos,lt_of_le_of_ne bound ne⟩
    · intro i _ j _ h
      exact Nat.succ.inj (y_injective a d h)
  rw [Int.card_Ioo] at cap
  have eq := card_sdiff_add_card_eq_card (show B ⊆ F from filter_subset _ _)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a257881_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 d z hd hz
  obtain ⟨K,hK⟩ := h2 d z hd hz
  refine ⟨K,fun N hn => ?_⟩
  let F := (range N).filter fun j => 0 < y 0 d (j+1)
  have hc : Monotone (fun i : ℕ => i / 16) :=
    fun _ _ h => Nat.div_le_div_right h
  have ht := (h1 (x 0 d) (x_injective 0 d) _ hc N F (filter_subset _ _) z).2
  have hb := hK N hn
  have eq : (range N).filter (fun j => 0 < y 0 d (j+1) ∧ ∃ i ≤ j, x 0 d i = x 0 d j + z) =
      F.filter (fun j => ∃ i ≤ j, x 0 d i = x 0 d j + z) := by
    unfold F
    rw [filter_filter]
  rw [eq]
  have combine {b t a : ℕ} (h : b + t ≤ a) (g : 100*a ≤ 48*N + 100*t) :
      100*b ≤ 48*N := by omega
  exact combine ht hb

end OMA.R_oeis_a257881_R1_H2_R1_H1_R1_H2_R1
