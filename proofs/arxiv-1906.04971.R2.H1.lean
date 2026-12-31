-- Source: Bruce Kleiner, "A new proof of Gromov's theorem on groups of polynomial growth",
-- J. Amer. Math. Soc. 23 (2010), 815-829 (arXiv:0710.4593); and Tom Meyerovitch, Idan Perl,
-- Matthew Tointon, and Ariel Yadin, "Polynomials and harmonic functions on discrete groups",
-- Trans. Amer. Math. Soc. 369 (2017), 2205-2229 (arXiv:1503.00568).

import OMAReductions.R_arxiv_1906_04971_R2
import Mathlib

open Finset Matrix
open scoped BigOperators

namespace KleinerR2H1

open OMA.S_arxiv_1906_04971

/-! ### Part 1: Word length, metric balls, and symmetric generating subset of `supp(μ)` -/

private lemma list_prod_reverse_inv {G : Type*} [Group G] (w : List G) :
    (w.reverse.map (·⁻¹)).prod = w.prod⁻¹ := by
  induction w with
  | nil => simp
  | cons a t ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ih, List.prod_cons, _root_.mul_inv_rev]

private lemma exists_word_of_closure {G : Type*} [Group G] {A : Set G}
    (hsym : ∀ s ∈ A, s⁻¹ ∈ A) {x : G} (hx : x ∈ Subgroup.closure A) :
    ∃ w : List G, (∀ s ∈ w, s ∈ A) ∧ w.prod = x := by
  refine Subgroup.closure_induction (p := fun y _ => ∃ w : List G, (∀ s ∈ w, s ∈ A) ∧ w.prod = y)
    (fun s hs => ⟨[s], by simpa, by simp⟩)
    ⟨[], by simp, by simp⟩
    (fun _ _ _ _ ⟨wx, hwx, hx'⟩ ⟨wy, hwy, hy'⟩ =>
      ⟨wx ++ wy, fun s hs => by
        rcases List.mem_append.mp hs with h | h
        · exact hwx s h
        · exact hwy s h, by simp [hx', hy']⟩)
    (fun _ _ ⟨wx, hwx, hx'⟩ =>
      ⟨wx.reverse.map (·⁻¹), fun s hs => by
        rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
        exact hsym t (hwx t (List.mem_reverse.mp ht)),
        by rw [list_prod_reverse_inv, hx']⟩)
    hx

private lemma wordLength_set_nonempty {G : Type*} [Group G] {S : Finset G}
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) (x : G) :
    {n | ∃ w : List G, w.length = n ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod = x}.Nonempty := by
  have hx : x ∈ Subgroup.closure (S : Set G) := by rw [hgen]; trivial
  obtain ⟨w, hw, hprod⟩ := exists_word_of_closure (A := (S : Set G)) (fun s hs => hsym s hs) hx
  exact ⟨w.length, w, rfl, hw, hprod⟩

private lemma exists_minimal_word {G : Type*} [Group G] {S : Finset G}
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) (x : G) :
    ∃ w : List G, w.length = wordLength S x ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod = x :=
  Nat.sInf_mem (wordLength_set_nonempty hsym hgen x)

private lemma wordLength_le_of_word {G : Type*} [Group G] {S : Finset G}
    {w : List G} (hw : ∀ s ∈ w, s ∈ S) :
    wordLength S w.prod ≤ w.length :=
  Nat.sInf_le ⟨w, rfl, hw, rfl⟩

private lemma wordLength_one {G : Type*} [Group G] (S : Finset G) :
    wordLength S 1 = 0 := by
  have h : wordLength S 1 ≤ 0 := Nat.sInf_le ⟨[], rfl, by simp, rfl⟩
  omega

private lemma wordLength_of_mem {G : Type*} [Group G] {S : Finset G} {s : G} (hs : s ∈ S) :
    wordLength S s ≤ 1 :=
  Nat.sInf_le ⟨[s], rfl, by simpa using hs, by simp⟩

private lemma wordLength_mul_le {G : Type*} [Group G] {S : Finset G}
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) (x y : G) :
    wordLength S (x * y) ≤ wordLength S x + wordLength S y := by
  obtain ⟨wx, hlenx, hwx, hpx⟩ := exists_minimal_word hsym hgen x
  obtain ⟨wy, hleny, hwy, hpy⟩ := exists_minimal_word hsym hgen y
  have h : wordLength S (wx ++ wy).prod ≤ (wx ++ wy).length :=
    wordLength_le_of_word (fun s hs => by
      rcases List.mem_append.mp hs with h | h
      · exact hwx s h
      · exact hwy s h)
  simpa [List.prod_append, List.length_append, hpx, hpy, hlenx, hleny] using h

private lemma wordLength_inv {G : Type*} [Group G] {S : Finset G}
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) (x : G) :
    wordLength S x⁻¹ = wordLength S x := by
  have hle : ∀ y : G, wordLength S y⁻¹ ≤ wordLength S y := fun y => by
    obtain ⟨w, hlen, hw, hp⟩ := exists_minimal_word hsym hgen y
    have h : wordLength S (w.reverse.map (·⁻¹)).prod ≤ (w.reverse.map (·⁻¹)).length :=
      wordLength_le_of_word (fun s hs => by
        rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
        exact hsym t (hw t (List.mem_reverse.mp ht)))
    rw [list_prod_reverse_inv, hp, List.length_map, List.length_reverse, hlen] at h
    exact h
  exact le_antisymm (hle x) (by simpa using hle x⁻¹)

private lemma wordLength_sub_abs_le {G : Type*} [Group G] {S : Finset G}
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) (x s : G) :
    |(wordLength S (x * s) : ℝ) - (wordLength S x : ℝ)| ≤ (wordLength S s : ℝ) := by
  have h1 : wordLength S (x * s) ≤ wordLength S x + wordLength S s :=
    wordLength_mul_le hsym hgen x s
  have h2 : wordLength S x ≤ wordLength S (x * s) + wordLength S s := by
    have := wordLength_mul_le hsym hgen (x * s) s⁻¹
    simpa [mul_assoc, wordLength_inv hsym hgen s] using this
  rw [abs_le]
  constructor
  · have : (wordLength S x : ℝ) ≤ (wordLength S (x * s) : ℝ) + (wordLength S s : ℝ) := by
      exact_mod_cast h2
    linarith
  · have : (wordLength S (x * s) : ℝ) ≤ (wordLength S x : ℝ) + (wordLength S s : ℝ) := by
      exact_mod_cast h1
    linarith

/-- Explicit finite word ball of radius `n` with respect to `S`. -/
private def ball {G : Type*} [Group G] [DecidableEq G] (S : Finset G) : ℕ → Finset G
  | 0 => {1}
  | n + 1 => ball S n ∪ (ball S n).biUnion (fun x => S.image (fun s => x * s))

private lemma ball_mono {G : Type*} [Group G] [DecidableEq G] (S : Finset G) :
    Monotone (ball S) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

private lemma prod_mem_ball_of_word {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
    (w : List G) (hw : ∀ s ∈ w, s ∈ S) :
    w.prod ∈ ball S w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [ball]
  | append_singleton l a ih =>
    have hl : ∀ s ∈ l, s ∈ S := fun s hs => hw s (List.mem_append_left _ hs)
    have ha : a ∈ S := hw a (by simp)
    have hmem : l.prod ∈ ball S l.length := ih hl
    rw [List.length_append, List.length_singleton, List.prod_append, List.prod_singleton]
    exact mem_union_right _ (mem_biUnion.mpr ⟨l.prod, hmem, mem_image.mpr ⟨a, ha, rfl⟩⟩)

private lemma mem_ball_iff {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (n : ℕ) (x : G) :
    x ∈ ball S n ↔ wordLength S x ≤ n := by
  constructor
  · induction n generalizing x with
    | zero =>
      intro hx
      simp only [ball, mem_singleton] at hx
      subst hx
      simp [wordLength_one]
    | succ n ih =>
      intro hx
      simp only [ball, mem_union, mem_biUnion, mem_image] at hx
      rcases hx with hx | ⟨y, hy, s, hs, rfl⟩
      · exact Nat.le_succ_of_le (ih _ hx)
      · calc wordLength S (y * s)
            ≤ wordLength S y + wordLength S s := wordLength_mul_le hsym hgen y s
          _ ≤ n + 1 := Nat.add_le_add (ih _ hy) (wordLength_of_mem hs)
  · intro hle
    obtain ⟨w, hlen, hw, hprod⟩ := exists_minimal_word hsym hgen x
    have hmem : x ∈ ball S w.length := hprod ▸ prod_mem_ball_of_word w hw
    exact ball_mono S (hlen ▸ hle) hmem

private lemma one_mem_ball {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) (n : ℕ) :
    (1 : G) ∈ ball S n := by
  rw [mem_ball_iff hsym hgen, wordLength_one]
  exact Nat.zero_le n

private lemma ball_card_pos {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) (n : ℕ) :
    0 < (ball S n).card :=
  Finset.card_pos.mpr ⟨1, one_mem_ball hsym hgen n⟩

private lemma ncard_wordLength_eq_ball_card {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) (n : ℕ) :
    {x : G | wordLength S x ≤ n}.ncard = (ball S n).card := by
  have heq : {x : G | wordLength S x ≤ n} = (ball S n : Set G) := by
    ext x; simp [mem_ball_iff hsym hgen]
  rw [heq, Set.ncard_coe_finset]

private lemma wordLength_bilip {G : Type*} [Group G] {S T : Finset G}
    (hsymS : ∀ s ∈ S, s⁻¹ ∈ S) (hgenS : Subgroup.closure (S : Set G) = ⊤)
    (hsymT : ∀ t ∈ T, t⁻¹ ∈ T) (hgenT : Subgroup.closure (T : Set G) = ⊤) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ x : G, wordLength T x ≤ L * wordLength S x := by
  classical
  let L : ℕ := 1 + S.sup (wordLength T)
  refine ⟨L, by omega, fun x => ?_⟩
  obtain ⟨w, hlen, hw, hprod⟩ := exists_minimal_word hsymS hgenS x
  have hword : ∀ u : List G, (∀ s ∈ u, s ∈ S) → wordLength T u.prod ≤ L * u.length := fun u => by
    induction u with
    | nil => intro _; simp [wordLength_one]
    | cons s ws ih =>
      intro hu
      have hs : s ∈ S := hu s (by simp)
      have hws : ∀ a ∈ ws, a ∈ S := fun a ha => hu a (List.mem_cons_of_mem s ha)
      have hlen_s : wordLength T s ≤ L :=
        Nat.le_trans (Finset.le_sup (f := wordLength T) hs) (by omega)
      calc wordLength T (s * ws.prod)
          ≤ wordLength T s + wordLength T ws.prod := wordLength_mul_le hsymT hgenT s ws.prod
        _ ≤ L + L * ws.length := Nat.add_le_add hlen_s (ih hws)
        _ = L * (ws.length + 1) := by ring
  simpa [hlen, hprod] using hword w hw

private lemma exists_finset_supp_gen {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (μ : G → ℝ) (hadm : admissible S μ) :
    ∃ T : Finset G,
      (∀ t ∈ T, 0 < μ t) ∧
      (∀ t ∈ T, t⁻¹ ∈ T) ∧
      Subgroup.closure (T : Set G) = ⊤ := by
  have hsym_supp : ∀ x ∈ {x : G | 0 < μ x}, x⁻¹ ∈ {x : G | 0 < μ x} := fun x hx => by
    show 0 < μ x⁻¹
    rw [hadm.2.2.2.1 x]
    exact hx
  have hword : ∀ s ∈ S, ∃ w : List G, (∀ t ∈ w, 0 < μ t) ∧ w.prod = s := fun s _ => by
    have hs : s ∈ Subgroup.closure {x : G | 0 < μ x} := by rw [hadm.2.2.1]; trivial
    exact exists_word_of_closure hsym_supp hs
  choose w hw hprod using hword
  let T0 : Finset G := S.attach.biUnion (fun s => (w s.1 s.2).toFinset)
  let T : Finset G := T0 ∪ T0.image (·⁻¹)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro t ht
    simp only [T, T0, mem_union, mem_image, mem_biUnion, mem_attach, true_and,
      List.mem_toFinset, Subtype.exists] at ht
    rcases ht with ⟨s, hs, ht'⟩ | ⟨u, ⟨s, hs, hu'⟩, rfl⟩
    · exact hw s hs t ht'
    · rw [hadm.2.2.2.1 u]
      exact hw s hs u hu'
  · intro t ht
    simp only [T, mem_union, mem_image] at ht ⊢
    rcases ht with ht | ⟨u, hu, rfl⟩
    · exact Or.inr ⟨t, ht, rfl⟩
    · exact Or.inl (by simpa using hu)
  · rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    intro s hs
    have hsub : ∀ t ∈ w s hs, t ∈ Subgroup.closure (T : Set G) := fun t ht => by
      apply Subgroup.subset_closure
      exact mem_union_left _ (mem_biUnion.mpr ⟨⟨s, hs⟩, mem_attach _ _, List.mem_toFinset.mpr ht⟩)
    rw [← hprod s hs]
    exact Subgroup.list_prod_mem _ hsub

/-! ### Part 2: Exponential weights, summability, and polynomial norm growth -/

private noncomputable def phi {G : Type*} [Group G] (T : Finset G) (R : ℝ) (x : G) : ℝ :=
  Real.exp (- (wordLength T x : ℝ) / R)

private noncomputable def weight {G : Type*} [Group G] (T : Finset G) (R : ℝ) (x : G) : ℝ :=
  (phi T R x) ^ 2

private lemma phi_pos {G : Type*} [Group G] (T : Finset G) (R : ℝ) (x : G) :
    0 < phi T R x :=
  Real.exp_pos _

private lemma weight_pos {G : Type*} [Group G] (T : Finset G) (R : ℝ) (x : G) :
    0 < weight T R x :=
  sq_pos_of_pos (phi_pos T R x)

private lemma weight_eq_exp {G : Type*} [Group G] (T : Finset G) (R : ℝ) (x : G) :
    weight T R x = Real.exp (- 2 * (wordLength T x : ℝ) / R) := by
  unfold weight phi
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private lemma weight_le_one {G : Type*} [Group G] (T : Finset G) {R : ℝ} (hR : 0 < R) (x : G) :
    weight T R x ≤ 1 := by
  rw [weight_eq_exp]
  refine Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg ?_ hR.le)
  linarith [Nat.cast_nonneg (α := ℝ) (wordLength T x)]

private lemma weight_mono_R {G : Type*} [Group G] (T : Finset G) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hle : R₁ ≤ R₂) (x : G) :
    weight T R₁ x ≤ weight T R₂ x := by
  rw [weight_eq_exp, weight_eq_exp]
  apply Real.exp_le_exp.mpr
  have hnum : 0 ≤ 2 * (wordLength T x : ℝ) := by positivity
  have hdiv : 2 * (wordLength T x : ℝ) / R₂ ≤ 2 * (wordLength T x : ℝ) / R₁ :=
    div_le_div_of_nonneg_left hnum hR₁ hle
  have heq1 : -2 * (wordLength T x : ℝ) / R₁ = -(2 * (wordLength T x : ℝ) / R₁) := by ring
  have heq2 : -2 * (wordLength T x : ℝ) / R₂ = -(2 * (wordLength T x : ℝ) / R₂) := by ring
  rw [heq1, heq2]
  linarith

private lemma abs_exp_sub_one_le (t : ℝ) :
    |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht))]
    have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have h2 : (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  · rw [abs_of_nonpos ht, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht))]
    have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have h2 : 1 ≤ Real.exp (-t) := Real.one_le_exp (neg_nonneg.mpr ht)
    nlinarith

private lemma phi_diff_le {G : Type*} [Group G] {T : Finset G}
    (hsym : ∀ t ∈ T, t⁻¹ ∈ T) (hgen : Subgroup.closure (T : Set G) = ⊤)
    {ε R : ℝ} (hε : 0 < ε) (hR : 4 / ε ≤ R) (x s : G) :
    |phi T R (x * s) - phi T R x| ≤
      phi T R x * ((wordLength T s : ℝ) / R) * Real.exp ((ε / 4) * (wordLength T s : ℝ)) := by
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hdiff : |-(wordLength T (x * s) : ℝ) / R - (-(wordLength T x : ℝ) / R)| ≤
      (wordLength T s : ℝ) / R := by
    have h1 : -(wordLength T (x * s) : ℝ) / R - (-(wordLength T x : ℝ) / R) =
        -((wordLength T (x * s) : ℝ) - (wordLength T x : ℝ)) / R := by ring
    rw [h1, abs_div, abs_neg, abs_of_pos hRpos]
    exact div_le_div_of_nonneg_right (wordLength_sub_abs_le hsym hgen x s) hRpos.le
  let t : ℝ := -(wordLength T (x * s) : ℝ) / R - (-(wordLength T x : ℝ) / R)
  have hfac : phi T R (x * s) - phi T R x = phi T R x * (Real.exp t - 1) := by
    unfold phi
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  rw [hfac, abs_mul, abs_of_pos (phi_pos T R x)]
  have h1 : |Real.exp t - 1| ≤ |t| * Real.exp |t| := abs_exp_sub_one_le t
  have h2 : |t| * Real.exp |t| ≤ ((wordLength T s : ℝ) / R) * Real.exp ((wordLength T s : ℝ) / R) :=
    mul_le_mul hdiff (Real.exp_le_exp.mpr hdiff) (Real.exp_pos _).le (by positivity)
  have h3 : (wordLength T s : ℝ) / R ≤ (ε / 4) * (wordLength T s : ℝ) := by
    have hinv : 1 / R ≤ ε / 4 := by
      rw [div_le_div_iff₀ hRpos (by norm_num : (0 : ℝ) < 4)]
      have := (div_le_iff₀ hε).mp hR
      linarith
    calc (wordLength T s : ℝ) / R
        = (1 / R) * (wordLength T s : ℝ) := by ring
      _ ≤ (ε / 4) * (wordLength T s : ℝ) :=
          mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg _)
  have h4 : Real.exp ((wordLength T s : ℝ) / R) ≤ Real.exp ((ε / 4) * (wordLength T s : ℝ)) :=
    Real.exp_le_exp.mpr h3
  calc phi T R x * |Real.exp t - 1|
      ≤ phi T R x * (((wordLength T s : ℝ) / R) * Real.exp ((wordLength T s : ℝ) / R)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (phi_pos T R x).le
    _ ≤ phi T R x * (((wordLength T s : ℝ) / R) * Real.exp ((ε / 4) * (wordLength T s : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h4 (by positivity)) (phi_pos T R x).le
    _ = phi T R x * ((wordLength T s : ℝ) / R) * Real.exp ((ε / 4) * (wordLength T s : ℝ)) := by ring

private lemma exp_neg_two_div_le (n m : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    Real.exp (- 2 * (n : ℝ) / R) ≤
      Real.exp 2 * (m.factorial : ℝ) * R ^ m / ((n + 1 : ℕ) : ℝ) ^ m := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hstep1 : Real.exp (- 2 * (n : ℝ) / R) =
      Real.exp (2 / R) * Real.exp (- (2 * ((n + 1 : ℕ) : ℝ)) / R) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hstep1]
  have h2R : Real.exp (2 / R) ≤ Real.exp 2 :=
    Real.exp_le_exp.mpr (div_le_self (by norm_num) hR)
  have hexp_t : ((2 * ((n + 1 : ℕ) : ℝ)) / R) ^ m / (m.factorial : ℝ) ≤
      Real.exp ((2 * ((n + 1 : ℕ) : ℝ)) / R) :=
    Real.pow_div_factorial_le_exp _ (by positivity) m
  have hpos_pow : 0 < ((2 * ((n + 1 : ℕ) : ℝ)) / R) ^ m := by positivity
  have hmf : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hinv_exp : Real.exp (- (2 * ((n + 1 : ℕ) : ℝ)) / R) ≤
      (m.factorial : ℝ) * R ^ m / (2 * ((n + 1 : ℕ) : ℝ)) ^ m := by
    rw [neg_div, Real.exp_neg]
    have hinv := inv_anti₀ (div_pos hpos_pow hmf) hexp_t
    have heq_rhs : (((2 * ((n + 1 : ℕ) : ℝ)) / R) ^ m / (m.factorial : ℝ))⁻¹ =
        (m.factorial : ℝ) * R ^ m / (2 * ((n + 1 : ℕ) : ℝ)) ^ m := by
      rw [inv_div, div_pow, div_div_eq_mul_div]
    exact heq_rhs ▸ hinv
  have h2m : ((n + 1 : ℕ) : ℝ) ^ m ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ m := by
    rw [mul_pow]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have h2 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ m := by positivity
    nlinarith
  have hinv_exp2 : Real.exp (- (2 * ((n + 1 : ℕ) : ℝ)) / R) ≤
      (m.factorial : ℝ) * R ^ m / ((n + 1 : ℕ) : ℝ) ^ m :=
    hinv_exp.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h2m)
  calc Real.exp (2 / R) * Real.exp (- (2 * ((n + 1 : ℕ) : ℝ)) / R)
      ≤ Real.exp 2 * ((m.factorial : ℝ) * R ^ m / ((n + 1 : ℕ) : ℝ) ^ m) :=
        mul_le_mul h2R hinv_exp2 (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp 2 * (m.factorial : ℝ) * R ^ m / ((n + 1 : ℕ) : ℝ) ^ m := by ring

private lemma summable_one_div_succ_sq :
    Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have h : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.2 (by norm_num)
  exact (summable_nat_add_iff 1).2 h

private lemma summable_weight_poly {G : Type*} [Group G] [DecidableEq G] {T : Finset G}
    (hsym : ∀ t ∈ T, t⁻¹ ∈ T) (hgen : Subgroup.closure (T : Set G) = ⊤)
    {C_vol : ℝ} {d : ℕ} (hC_vol : 0 < C_vol)
    (hvol : ∀ n : ℕ, ((ball T n).card : ℝ) ≤ C_vol * ((n + 1 : ℕ) : ℝ) ^ d)
    (k : ℕ) :
    ∃ C_b : ℝ, 0 < C_b ∧ ∀ R : ℝ, 1 ≤ R →
      Summable (fun x : G => weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ k) ∧
      (∑' x : G, weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ k) ≤ C_b * R ^ (d + k + 2) := by
  let m : ℕ := d + k + 2
  have hsum_inv := summable_one_div_succ_sq
  let S2 : ℝ := ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2
  have hS2_pos : 0 < S2 := by
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / ((0 + 1 : ℕ) : ℝ) ^ 2) ?_
    exact hsum_inv.le_tsum 0 (fun _ _ => by positivity)
  let C_b : ℝ := C_vol * Real.exp 2 * (m.factorial : ℝ) * S2
  have hCb_pos : 0 < C_b := by positivity
  refine ⟨C_b, hCb_pos, fun R hR => ?_⟩
  have hbound_fin : ∀ F : Finset G,
      ∑ x ∈ F, weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ k ≤ C_b * R ^ m := by
    intro F
    let N : ℕ := F.sup (wordLength T)
    have hFsub : F ⊆ ball T N := fun x hx =>
      (mem_ball_iff hsym hgen N x).mpr (Finset.le_sup (f := wordLength T) hx)
    have h1 : ∑ x ∈ F, weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ k ≤
        ∑ x ∈ ball T N, weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg hFsub (fun x _ _ =>
        mul_nonneg (weight_pos T R x).le (pow_nonneg (Nat.cast_nonneg _) _))
    have h2 : ∑ x ∈ ball T N, weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ k =
        ∑ n ∈ Finset.range (N + 1),
          ∑ x ∈ (ball T N).filter (fun x => wordLength T x = n),
            weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ k := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := wordLength T) (t := Finset.range (N + 1))]
      intro x hx
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le ((mem_ball_iff hsym hgen N x).mp hx)
    have h3 : ∑ n ∈ Finset.range (N + 1),
          ∑ x ∈ (ball T N).filter (fun x => wordLength T x = n),
            weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ k ≤
        ∑ n ∈ Finset.range (N + 1),
          C_vol * Real.exp 2 * (m.factorial : ℝ) * R ^ m * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun n _ => ?_
      have hsub_n : (ball T N).filter (fun x => wordLength T x = n) ⊆ ball T n := fun x hx => by
        rw [Finset.mem_filter] at hx
        exact (mem_ball_iff hsym hgen n x).mpr hx.2.le
      have hcard_n : (((ball T N).filter (fun x => wordLength T x = n)).card : ℝ) ≤
          C_vol * ((n + 1 : ℕ) : ℝ) ^ d :=
        le_trans (by exact_mod_cast Finset.card_le_card hsub_n) (hvol n)
      have heq_n : ∑ x ∈ (ball T N).filter (fun x => wordLength T x = n),
            weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ k =
          (((ball T N).filter (fun x => wordLength T x = n)).card : ℝ) *
            (Real.exp (- 2 * (n : ℝ) / R) * ((n + 1 : ℕ) : ℝ) ^ k) := by
        rw [Finset.sum_congr rfl (fun x hx => by
          rw [weight_eq_exp, (Finset.mem_filter.mp hx).2])]
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [heq_n]
      have h_exp_neg := exp_neg_two_div_le n m hR
      have hnp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      calc (((ball T N).filter (fun x => wordLength T x = n)).card : ℝ) *
            (Real.exp (- 2 * (n : ℝ) / R) * ((n + 1 : ℕ) : ℝ) ^ k)
          ≤ (C_vol * ((n + 1 : ℕ) : ℝ) ^ d) *
            ((Real.exp 2 * (m.factorial : ℝ) * R ^ m / ((n + 1 : ℕ) : ℝ) ^ m) *
              ((n + 1 : ℕ) : ℝ) ^ k) :=
            mul_le_mul hcard_n
              (mul_le_mul_of_nonneg_right h_exp_neg (by positivity))
              (by positivity) (by positivity)
        _ = C_vol * Real.exp 2 * (m.factorial : ℝ) * R ^ m *
            (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
            have hm_eq : ((n + 1 : ℕ) : ℝ) ^ m =
                ((n + 1 : ℕ) : ℝ) ^ d * ((n + 1 : ℕ) : ℝ) ^ k * ((n + 1 : ℕ) : ℝ) ^ 2 := by
              simp only [m, pow_add]
            rw [hm_eq]
            field_simp [hnp.ne']
    have h4 : ∑ n ∈ Finset.range (N + 1),
          C_vol * Real.exp 2 * (m.factorial : ℝ) * R ^ m * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) ≤
        C_b * R ^ m := by
      rw [← Finset.mul_sum]
      have hsum_le : ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ S2 :=
        hsum_inv.sum_le_tsum _ (fun _ _ => by positivity)
      calc C_vol * Real.exp 2 * (m.factorial : ℝ) * R ^ m *
            ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2
          ≤ C_vol * Real.exp 2 * (m.factorial : ℝ) * R ^ m * S2 :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = C_b * R ^ m := by ring
    exact h1.trans (h2.le.trans (h3.trans h4))
  have hsumm : Summable (fun x : G => weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ k) :=
    summable_of_sum_le (fun x => mul_nonneg (weight_pos T R x).le (pow_nonneg (Nat.cast_nonneg _) _)) hbound_fin
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hbound_fin⟩

private lemma summable_mu_sq_exp {G : Type*} [Group G] {T : Finset G} {μ : G → ℝ}
    (hnn : ∀ x, 0 ≤ μ x) {ε : ℝ} (hε : 0 < ε)
    (hexp : Summable (fun s => μ s * Real.exp (ε * (wordLength T s : ℝ)))) :
    Summable (fun s => μ s * (wordLength T s : ℝ) ^ 2 * Real.exp ((ε / 2) * (wordLength T s : ℝ))) := by
  refine Summable.of_nonneg_of_le
    (fun s => mul_nonneg (mul_nonneg (hnn s) (sq_nonneg _)) (Real.exp_pos _).le)
    (fun s => ?_) (hexp.mul_left (8 / ε ^ 2))
  have hle := Real.pow_div_factorial_le_exp ((ε / 2) * (wordLength T s : ℝ)) (by positivity) 2
  have hsq : (wordLength T s : ℝ) ^ 2 ≤ (8 / ε ^ 2) * Real.exp ((ε / 2) * (wordLength T s : ℝ)) := by
    have hfac : (2 : ℕ).factorial = 2 := rfl
    rw [hfac] at hle
    have hε2 : 0 < ε ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hε2]
    nlinarith [Real.exp_pos ((ε / 2) * (wordLength T s : ℝ))]
  calc μ s * (wordLength T s : ℝ) ^ 2 * Real.exp ((ε / 2) * (wordLength T s : ℝ))
      ≤ μ s * ((8 / ε ^ 2) * Real.exp ((ε / 2) * (wordLength T s : ℝ))) *
          Real.exp ((ε / 2) * (wordLength T s : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (hnn s)) (Real.exp_pos _).le
    _ = (8 / ε ^ 2) * (μ s * (Real.exp ((ε / 2) * (wordLength T s : ℝ)) *
          Real.exp ((ε / 2) * (wordLength T s : ℝ)))) := by ring
    _ = (8 / ε ^ 2) * (μ s * Real.exp (ε * (wordLength T s : ℝ))) := by
        rw [← Real.exp_add]; congr 3; ring

private lemma summable_mu_linear {G : Type*} [Group G] {T : Finset G} {μ : G → ℝ}
    (hnn : ∀ x, 0 ≤ μ x) {ε : ℝ} (hε : 0 < ε)
    (hexp : Summable (fun s => μ s * Real.exp (ε * (wordLength T s : ℝ)))) :
    Summable (fun s => μ s * (1 + (wordLength T s : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun s => mul_nonneg (hnn s) (by positivity))
    (fun s => ?_) (hexp.mul_left (1 + 1 / ε))
  have h1 : 1 + (wordLength T s : ℝ) ≤ (1 + 1 / ε) * Real.exp (ε * (wordLength T s : ℝ)) := by
    have hlin : ε * (wordLength T s : ℝ) + 1 ≤ Real.exp (ε * (wordLength T s : ℝ)) :=
      Real.add_one_le_exp _
    have hle1 : 1 ≤ Real.exp (ε * (wordLength T s : ℝ)) :=
      Real.one_le_exp (by positivity)
    have hle2 : (wordLength T s : ℝ) ≤ (1 / ε) * Real.exp (ε * (wordLength T s : ℝ)) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hε]
      linarith
    linarith
  calc μ s * (1 + (wordLength T s : ℝ))
      ≤ μ s * ((1 + 1 / ε) * Real.exp (ε * (wordLength T s : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (hnn s)
    _ = (1 + 1 / ε) * (μ s * Real.exp (ε * (wordLength T s : ℝ))) := by ring

private lemma summable_mu_quad {G : Type*} [Group G] {T : Finset G} {μ : G → ℝ}
    (hnn : ∀ x, 0 ≤ μ x) {ε : ℝ} (hε : 0 < ε)
    (hexp : Summable (fun s => μ s * Real.exp (ε * (wordLength T s : ℝ)))) :
    Summable (fun s => μ s * (1 + (wordLength T s : ℝ)) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun s => mul_nonneg (hnn s) (sq_nonneg _))
    (fun s => ?_) (hexp.mul_left (2 + 4 / ε ^ 2))
  have hle := Real.pow_div_factorial_le_exp (ε * (wordLength T s : ℝ)) (by positivity) 2
  have hsq : (wordLength T s : ℝ) ^ 2 ≤ (2 / ε ^ 2) * Real.exp (ε * (wordLength T s : ℝ)) := by
    have hfac : (2 : ℕ).factorial = 2 := rfl
    rw [hfac] at hle
    have hε2 : 0 < ε ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hε2]
    nlinarith [Real.exp_pos (ε * (wordLength T s : ℝ))]
  have h1 : (1 + (wordLength T s : ℝ)) ^ 2 ≤ 2 + 2 * (wordLength T s : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((wordLength T s : ℝ) - 1)]
  have h2 : 1 ≤ Real.exp (ε * (wordLength T s : ℝ)) := Real.one_le_exp (by positivity)
  have h3 : (1 + (wordLength T s : ℝ)) ^ 2 ≤
      (2 + 4 / ε ^ 2) * Real.exp (ε * (wordLength T s : ℝ)) := by
    have h4 : 2 * ((2 / ε ^ 2) * Real.exp (ε * (wordLength T s : ℝ))) =
        (4 / ε ^ 2) * Real.exp (ε * (wordLength T s : ℝ)) := by ring
    have h5 : (2 + 4 / ε ^ 2) * Real.exp (ε * (wordLength T s : ℝ)) =
        2 * Real.exp (ε * (wordLength T s : ℝ)) +
          (4 / ε ^ 2) * Real.exp (ε * (wordLength T s : ℝ)) := by ring
    linarith
  calc μ s * (1 + (wordLength T s : ℝ)) ^ 2
      ≤ μ s * ((2 + 4 / ε ^ 2) * Real.exp (ε * (wordLength T s : ℝ))) :=
        mul_le_mul_of_nonneg_left h3 (hnn s)
    _ = (2 + 4 / ε ^ 2) * (μ s * Real.exp (ε * (wordLength T s : ℝ))) := by ring

/-! ### Part 3: Global Exponential-Weight Caccioppoli Inequality -/

private lemma caccioppoli_pointwise (a b u v : ℝ) :
    (3 / 8 : ℝ) * (u ^ 2 + v ^ 2) * (b - a) ^ 2 - 2 * (v - u) ^ 2 * (a ^ 2 + b ^ 2) ≤
      (b - a) * (v ^ 2 * b - u ^ 2 * a) := by
  nlinarith [sq_nonneg ((v + u) * (b - a) / 4 + (v - u) * (b + a)),
    mul_nonneg (sq_nonneg (u - v)) (sq_nonneg (b - a)),
    mul_nonneg (sq_nonneg (v - u)) (sq_nonneg (a - b))]

private lemma diff_abs_bound {G : Type*} [Group G] {T : Finset G}
    (hsym : ∀ t ∈ T, t⁻¹ ∈ T) (hgen : Subgroup.closure (T : Set G) = ⊤)
    {f : G → ℝ} {Cf : ℝ} (hCf_pos : 0 < Cf)
    (hCf : ∀ x, |f x| ≤ Cf * (1 + (wordLength T x : ℝ))) (x s : G) :
    |f (x * s) - f x| ≤
      2 * Cf * ((wordLength T x + 1 : ℕ) : ℝ) * (1 + (wordLength T s : ℝ)) := by
  have hxs_len : (wordLength T (x * s) : ℝ) ≤ (wordLength T x : ℝ) + (wordLength T s : ℝ) := by
    exact_mod_cast wordLength_mul_le hsym hgen x s
  have hfx : |f x| ≤ Cf * (1 + (wordLength T x : ℝ)) := hCf x
  have hfxs : |f (x * s)| ≤ Cf * (1 + (wordLength T x : ℝ) + (wordLength T s : ℝ)) := by
    have := hCf (x * s); nlinarith
  have htri : |f (x * s) - f x| ≤ |f (x * s)| + |f x| := by
    simpa [sub_eq_add_neg] using abs_add_le (f (x * s)) (-f x)
  have hnum : (1 + (wordLength T x : ℝ) + (wordLength T s : ℝ)) + (1 + (wordLength T x : ℝ)) ≤
      2 * ((wordLength T x : ℝ) + 1) * (1 + (wordLength T s : ℝ)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (wordLength T x),
      Nat.cast_nonneg (α := ℝ) (wordLength T s)]
  have hmul := mul_le_mul_of_nonneg_left hnum hCf_pos.le
  push_cast
  linarith

set_option maxHeartbeats 600000 in
private lemma caccioppoli_symm_zero {G : Type*} [Group G] {T : Finset G}
    (hsym : ∀ t ∈ T, t⁻¹ ∈ T) (hgen : Subgroup.closure (T : Set G) = ⊤)
    {μ : G → ℝ} (hnn : ∀ x, 0 ≤ μ x) (hsum1 : HasSum μ 1) (hmu_sym : ∀ x, μ x⁻¹ = μ x)
    {R : ℝ}
    (hw2 : Summable (fun x : G => weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2))
    (hmu_lin : Summable (fun s : G => μ s * (1 + (wordLength T s : ℝ))))
    {f : G → ℝ} (hf : f ∈ harmonicFunctions T μ) :
    let A : G × G → ℝ := fun p =>
      μ p.2 * (f (p.1 * p.2) - f p.1) *
        (weight T R (p.1 * p.2) * f (p.1 * p.2) - weight T R p.1 * f p.1)
    Summable A ∧ ∑' p : G × G, A p = 0 := by
  intro A
  obtain ⟨hharm, Cf, hCf_pos, hCf⟩ := hf
  let σ : G × G ≃ G × G :=
    { toFun := fun p => (p.1 * p.2, p.2⁻¹)
      invFun := fun p => (p.1 * p.2, p.2⁻¹)
      left_inv := fun ⟨x, s⟩ => by simp [mul_assoc]
      right_inv := fun ⟨x, s⟩ => by simp [mul_assoc] }
  let B₂ : G × G → ℝ := fun p => - μ p.2 * weight T R p.1 * f p.1 * (f (p.1 * p.2) - f p.1)
  let B₁ : G × G → ℝ := fun p => B₂ (σ p)
  have hB₁_eq : ∀ p : G × G,
      B₁ p = μ p.2 * weight T R (p.1 * p.2) * f (p.1 * p.2) * (f (p.1 * p.2) - f p.1) := by
    intro ⟨x, s⟩
    simp only [B₁, B₂, σ, Equiv.coe_fn_mk, hmu_sym s, mul_inv_cancel_right]
    ring
  have hB₂_abs_summ : Summable (fun p : G × G => |B₂ p|) := by
    have hprod : Summable (fun p : G × G =>
        (weight T R p.1 * ((wordLength T p.1 + 1 : ℕ) : ℝ) ^ 2) *
          (μ p.2 * (1 + (wordLength T p.2 : ℝ)))) :=
      Summable.mul_of_nonneg hw2 hmu_lin
        (fun x => mul_nonneg (weight_pos T R x).le (sq_nonneg _))
        (fun s => mul_nonneg (hnn s) (by positivity))
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun ⟨x, s⟩ => ?_)
      (hprod.mul_left (2 * Cf ^ 2))
    have hfx : |f x| ≤ Cf * ((wordLength T x + 1 : ℕ) : ℝ) := by
      have := hCf x; push_cast; linarith
    have hdiff := diff_abs_bound hsym hgen hCf_pos hCf x s
    have hB2_abs : |B₂ (x, s)| = μ s * weight T R x * |f x| * |f (x * s) - f x| := by
      simp only [B₂, neg_mul, abs_neg, abs_mul, abs_of_nonneg (hnn s),
        abs_of_pos (weight_pos T R x)]
    rw [hB2_abs]
    have hmul : |f x| * |f (x * s) - f x| ≤
        2 * Cf ^ 2 * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2 * (1 + (wordLength T s : ℝ)) := by
      calc |f x| * |f (x * s) - f x|
          ≤ (Cf * ((wordLength T x + 1 : ℕ) : ℝ)) *
            (2 * Cf * ((wordLength T x + 1 : ℕ) : ℝ) * (1 + (wordLength T s : ℝ))) :=
            mul_le_mul hfx hdiff (abs_nonneg _) (by positivity)
        _ = 2 * Cf ^ 2 * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2 * (1 + (wordLength T s : ℝ)) := by ring
    calc μ s * weight T R x * |f x| * |f (x * s) - f x|
        = μ s * weight T R x * (|f x| * |f (x * s) - f x|) := by ring
      _ ≤ μ s * weight T R x *
          (2 * Cf ^ 2 * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2 * (1 + (wordLength T s : ℝ))) :=
          mul_le_mul_of_nonneg_left hmul (mul_nonneg (hnn s) (weight_pos T R x).le)
      _ = 2 * Cf ^ 2 * ((weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2) *
          (μ s * (1 + (wordLength T s : ℝ)))) := by ring
  have hB₂_summ : Summable B₂ := hB₂_abs_summ.of_abs
  have hB₁_summ : Summable B₁ := (σ.summable_iff).mpr hB₂_summ
  have hB₂_tsum : ∑' p : G × G, B₂ p = 0 := by
    rw [hB₂_summ.tsum_prod' (fun x => hB₂_summ.comp_injective (Prod.mk_right_injective x))]
    have hrow : ∀ x : G, ∑' s : G, B₂ (x, s) = 0 := fun x => by
      have h1 : HasSum (fun s => μ s * f (x * s)) (f x) := hharm x
      have h2 : HasSum (fun s => μ s * f x) (f x) := by
        simpa [one_mul] using hsum1.mul_right (f x)
      have h3 : HasSum (fun s => μ s * f (x * s) - μ s * f x) 0 := by
        simpa using h1.sub h2
      have h4 : HasSum (fun s => (- weight T R x * f x) * (μ s * f (x * s) - μ s * f x)) 0 := by
        simpa using h3.mul_left (- weight T R x * f x)
      have heq : (fun s => B₂ (x, s)) =
          fun s => (- weight T R x * f x) * (μ s * f (x * s) - μ s * f x) := by
        ext s; simp only [B₂]; ring
      rw [heq]
      exact h4.tsum_eq
    simp [hrow]
  have hB₁_tsum : ∑' p : G × G, B₁ p = 0 := by
    rw [σ.tsum_eq B₂, hB₂_tsum]
  have hA_eq : A = fun p => B₁ p + B₂ p := by
    ext ⟨x, s⟩
    simp only [A, hB₁_eq, B₂]
    ring
  refine ⟨by rw [hA_eq]; exact hB₁_summ.add hB₂_summ, ?_⟩
  rw [hA_eq, hB₁_summ.tsum_add hB₂_summ, hB₁_tsum, hB₂_tsum, add_zero]

private lemma tsum_prod_mul {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hg : Summable g) (hfg : Summable (fun p : α × β => f p.1 * g p.2)) :
    (∑' p : α × β, f p.1 * g p.2) = (∑' a : α, f a) * (∑' b : β, g b) := by
  rw [hfg.tsum_prod' (fun a => hg.mul_left (f a))]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right]

private lemma finset_sum_biUnion_le {α β : Type*} [DecidableEq α] [DecidableEq β] (P : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ P.biUnion t, f b ≤ ∑ a ∈ P, ∑ b ∈ t a, f b := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      rw [← Finset.sum_union_inter]
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

set_option maxHeartbeats 600000 in
private lemma caccioppoli_global {G : Type*} [Group G] {T : Finset G}
    (hsym : ∀ t ∈ T, t⁻¹ ∈ T) (hgen : Subgroup.closure (T : Set G) = ⊤)
    {μ : G → ℝ} (hnn : ∀ x, 0 ≤ μ x) (hsum1 : HasSum μ 1) (hmu_sym : ∀ x, μ x⁻¹ = μ x)
    {ε : ℝ} (hε : 0 < ε)
    (hexp : Summable (fun s => μ s * Real.exp (ε * (wordLength T s : ℝ))))
    {R : ℝ} (hR : 4 / ε ≤ R)
    (hw2 : Summable (fun x : G => weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2))
    {f : G → ℝ} (hf : f ∈ harmonicFunctions T μ) :
    let M_μ := ∑' s : G, μ s * (wordLength T s : ℝ) ^ 2 * Real.exp ((ε / 2) * (wordLength T s : ℝ))
    Summable (fun p : G × G => μ p.2 * weight T R p.1 * (f (p.1 * p.2) - f p.1) ^ 2) ∧
    (∑' p : G × G, μ p.2 * weight T R p.1 * (f (p.1 * p.2) - f p.1) ^ 2) ≤
      (32 / 3 * M_μ / R ^ 2) * (∑' x : G, weight T R x * (f x) ^ 2) := by
  intro M_μ
  have ⟨_, Cf, hCf_pos, hCf⟩ := hf
  have hmu_lin := summable_mu_linear hnn hε hexp
  have hmu_quad := summable_mu_quad hnn hε hexp
  have hmu_sq_exp := summable_mu_sq_exp hnn hε hexp
  have hwf2 : Summable (fun x : G => weight T R x * (f x) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun x => mul_nonneg (weight_pos T R x).le (sq_nonneg _))
      (fun x => ?_) (hw2.mul_left (Cf ^ 2))
    have hfx : (f x) ^ 2 ≤ Cf ^ 2 * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : |f x| ≤ Cf * ((wordLength T x + 1 : ℕ) : ℝ) := by
        have := hCf x; push_cast; linarith
      rw [← sq_abs (f x)]
      nlinarith [abs_nonneg (f x)]
    calc weight T R x * (f x) ^ 2
        ≤ weight T R x * (Cf ^ 2 * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hfx (weight_pos T R x).le
      _ = Cf ^ 2 * (weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2) := by ring
  obtain ⟨hA_summ, hA_tsum⟩ := caccioppoli_symm_zero hsym hgen hnn hsum1 hmu_sym hw2 hmu_lin hf
  let A : G × G → ℝ := fun p =>
    μ p.2 * (f (p.1 * p.2) - f p.1) *
      (weight T R (p.1 * p.2) * f (p.1 * p.2) - weight T R p.1 * f p.1)
  let σ : G × G ≃ G × G :=
    { toFun := fun p => (p.1 * p.2, p.2⁻¹)
      invFun := fun p => (p.1 * p.2, p.2⁻¹)
      left_inv := fun ⟨x, s⟩ => by simp [mul_assoc]
      right_inv := fun ⟨x, s⟩ => by simp [mul_assoc] }
  let E : G × G → ℝ := fun p => μ p.2 * weight T R p.1 * (f (p.1 * p.2) - f p.1) ^ 2
  have hE_summ : Summable E := by
    have hprod : Summable (fun p : G × G =>
        (weight T R p.1 * ((wordLength T p.1 + 1 : ℕ) : ℝ) ^ 2) *
          (μ p.2 * (1 + (wordLength T p.2 : ℝ)) ^ 2)) :=
      Summable.mul_of_nonneg hw2 hmu_quad
        (fun x => mul_nonneg (weight_pos T R x).le (sq_nonneg _))
        (fun s => mul_nonneg (hnn s) (sq_nonneg _))
    refine Summable.of_nonneg_of_le
      (fun p => mul_nonneg (mul_nonneg (hnn p.2) (weight_pos T R p.1).le) (sq_nonneg _))
      (fun ⟨x, s⟩ => ?_) (hprod.mul_left (4 * Cf ^ 2))
    have hdiff := diff_abs_bound hsym hgen hCf_pos hCf x s
    have hsq : (f (x * s) - f x) ^ 2 ≤
        4 * Cf ^ 2 * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2 * (1 + (wordLength T s : ℝ)) ^ 2 := by
      rw [← sq_abs (f (x * s) - f x)]
      nlinarith [abs_nonneg (f (x * s) - f x)]
    calc E (x, s)
        ≤ μ s * weight T R x *
          (4 * Cf ^ 2 * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2 * (1 + (wordLength T s : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg (hnn s) (weight_pos T R x).le)
      _ = 4 * Cf ^ 2 * ((weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2) *
          (μ s * (1 + (wordLength T s : ℝ)) ^ 2)) := by ring
  let g_μ : G → ℝ := fun s =>
    μ s * (wordLength T s : ℝ) ^ 2 * Real.exp ((ε / 2) * (wordLength T s : ℝ))
  let T₁ : G × G → ℝ := fun p => (2 / R ^ 2) * (weight T R p.1 * (f p.1) ^ 2) * g_μ p.2
  let T₂ : G × G → ℝ := fun p => T₁ (σ p)
  have hprod_wf_mu : Summable (fun p : G × G => (weight T R p.1 * (f p.1) ^ 2) * g_μ p.2) :=
    Summable.mul_of_nonneg hwf2 hmu_sq_exp
      (fun x => mul_nonneg (weight_pos T R x).le (sq_nonneg _))
      (fun s => mul_nonneg (mul_nonneg (hnn s) (sq_nonneg _)) (Real.exp_pos _).le)
  have hT₁_eq : ∀ p : G × G, T₁ p = (2 / R ^ 2) * ((weight T R p.1 * (f p.1) ^ 2) * g_μ p.2) := by
    intro p; simp only [T₁]; ring
  have hT₁_summ : Summable T₁ := by
    have heq : T₁ = fun p => (2 / R ^ 2) * ((weight T R p.1 * (f p.1) ^ 2) * g_μ p.2) := funext hT₁_eq
    rw [heq]
    exact hprod_wf_mu.mul_left (2 / R ^ 2)
  have hT₂_summ : Summable T₂ := (σ.summable_iff).mpr hT₁_summ
  have hmu_g : Summable g_μ := hmu_sq_exp
  have hT₁_tsum : ∑' p : G × G, T₁ p =
      (2 / R ^ 2) * (∑' x : G, weight T R x * (f x) ^ 2) * M_μ := by
    have hmul_tsum : (∑' p : G × G, (weight T R p.1 * (f p.1) ^ 2) * g_μ p.2) =
        (∑' x : G, weight T R x * (f x) ^ 2) * (∑' s : G, g_μ s) :=
      tsum_prod_mul (f := fun x : G => weight T R x * (f x) ^ 2) (g := g_μ) hmu_g hprod_wf_mu
    calc ∑' p : G × G, T₁ p
        = ∑' p : G × G, (2 / R ^ 2) * ((weight T R p.1 * (f p.1) ^ 2) * g_μ p.2) :=
          tsum_congr hT₁_eq
      _ = (2 / R ^ 2) * ∑' p : G × G, (weight T R p.1 * (f p.1) ^ 2) * g_μ p.2 :=
          tsum_mul_left
      _ = (2 / R ^ 2) * ((∑' x : G, weight T R x * (f x) ^ 2) * M_μ) := by
          rw [hmul_tsum]
      _ = (2 / R ^ 2) * (∑' x : G, weight T R x * (f x) ^ 2) * M_μ := by ring
  have hT₂_tsum : ∑' p : G × G, T₂ p = ∑' p : G × G, T₁ p := σ.tsum_eq T₁
  have hpt : ∀ p : G × G, (3 / 8 : ℝ) * E p ≤ A p + T₁ p + T₂ p := by
    intro ⟨x, s⟩
    have hcacc := caccioppoli_pointwise (f x) (f (x * s)) (phi T R x) (phi T R (x * s))
    have hexp2 : Real.exp ((ε / 4) * (wordLength T s : ℝ)) *
        Real.exp ((ε / 4) * (wordLength T s : ℝ)) =
        Real.exp ((ε / 2) * (wordLength T s : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hdiff1 : (phi T R (x * s) - phi T R x) ^ 2 ≤
        weight T R x * ((wordLength T s : ℝ) ^ 2 / R ^ 2) *
          Real.exp ((ε / 2) * (wordLength T s : ℝ)) := by
      have h1 := phi_diff_le hsym hgen hε hR x s
      calc (phi T R (x * s) - phi T R x) ^ 2
          = |phi T R (x * s) - phi T R x| ^ 2 := (sq_abs _).symm
        _ ≤ (phi T R x * ((wordLength T s : ℝ) / R) *
              Real.exp ((ε / 4) * (wordLength T s : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = weight T R x * ((wordLength T s : ℝ) ^ 2 / R ^ 2) *
              Real.exp ((ε / 2) * (wordLength T s : ℝ)) := by
            unfold weight
            rw [mul_pow, mul_pow, div_pow, sq (Real.exp _), hexp2]
    have hdiff2 : (phi T R (x * s) - phi T R x) ^ 2 ≤
        weight T R (x * s) * ((wordLength T s : ℝ) ^ 2 / R ^ 2) *
          Real.exp ((ε / 2) * (wordLength T s : ℝ)) := by
      have h1 := phi_diff_le hsym hgen hε hR (x * s) s⁻¹
      simp only [mul_inv_cancel_right, wordLength_inv hsym hgen s] at h1
      have h1' : |phi T R (x * s) - phi T R x| ≤
          phi T R (x * s) * ((wordLength T s : ℝ) / R) *
            Real.exp ((ε / 4) * (wordLength T s : ℝ)) := by
        simpa [abs_sub_comm] using h1
      calc (phi T R (x * s) - phi T R x) ^ 2
          = |phi T R (x * s) - phi T R x| ^ 2 := (sq_abs _).symm
        _ ≤ (phi T R (x * s) * ((wordLength T s : ℝ) / R) *
              Real.exp ((ε / 4) * (wordLength T s : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1' 2
        _ = weight T R (x * s) * ((wordLength T s : ℝ) ^ 2 / R ^ 2) *
              Real.exp ((ε / 2) * (wordLength T s : ℝ)) := by
            unfold weight
            rw [mul_pow, mul_pow, div_pow, sq (Real.exp _), hexp2]
    have hT2_val : T₂ (x, s) =
        (2 / R ^ 2) * (weight T R (x * s) * (f (x * s)) ^ 2) * g_μ s := by
      simp only [T₂, T₁, σ, g_μ, Equiv.coe_fn_mk, hmu_sym s, wordLength_inv hsym hgen s]
    have herr1 : 2 * μ s * (phi T R (x * s) - phi T R x) ^ 2 * (f x) ^ 2 ≤ T₁ (x, s) := by
      simp only [T₁, g_μ]
      have h := mul_le_mul_of_nonneg_left hdiff1
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hnn s)) (sq_nonneg (f x)))
      calc 2 * μ s * (phi T R (x * s) - phi T R x) ^ 2 * (f x) ^ 2
          = 2 * μ s * (f x) ^ 2 * (phi T R (x * s) - phi T R x) ^ 2 := by ring
        _ ≤ 2 * μ s * (f x) ^ 2 *
              (weight T R x * ((wordLength T s : ℝ) ^ 2 / R ^ 2) *
                Real.exp ((ε / 2) * (wordLength T s : ℝ))) := h
        _ = (2 / R ^ 2) * (weight T R x * (f x) ^ 2) *
              (μ s * (wordLength T s : ℝ) ^ 2 * Real.exp ((ε / 2) * (wordLength T s : ℝ))) := by ring
    have herr2 : 2 * μ s * (phi T R (x * s) - phi T R x) ^ 2 * (f (x * s)) ^ 2 ≤ T₂ (x, s) := by
      rw [hT2_val]
      simp only [g_μ]
      have h := mul_le_mul_of_nonneg_left hdiff2
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hnn s)) (sq_nonneg (f (x * s))))
      calc 2 * μ s * (phi T R (x * s) - phi T R x) ^ 2 * (f (x * s)) ^ 2
          = 2 * μ s * (f (x * s)) ^ 2 * (phi T R (x * s) - phi T R x) ^ 2 := by ring
        _ ≤ 2 * μ s * (f (x * s)) ^ 2 *
              (weight T R (x * s) * ((wordLength T s : ℝ) ^ 2 / R ^ 2) *
                Real.exp ((ε / 2) * (wordLength T s : ℝ))) := h
        _ = (2 / R ^ 2) * (weight T R (x * s) * (f (x * s)) ^ 2) *
              (μ s * (wordLength T s : ℝ) ^ 2 * Real.exp ((ε / 2) * (wordLength T s : ℝ))) := by ring
    have hstep : (3 / 8 : ℝ) * μ s * (weight T R x + weight T R (x * s)) * (f (x * s) - f x) ^ 2 -
        2 * μ s * (phi T R (x * s) - phi T R x) ^ 2 * ((f x) ^ 2 + (f (x * s)) ^ 2) ≤ A (x, s) := by
      have hm := mul_le_mul_of_nonneg_left hcacc (hnn s)
      simp only [A, weight]
      linarith
    have hnonneg_extra : 0 ≤ (3 / 8 : ℝ) * μ s * weight T R (x * s) * (f (x * s) - f x) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8) (hnn s)) (weight_pos T R _).le) (sq_nonneg _)
    simp only [E]
    linarith
  have htsum_le := Summable.tsum_le_tsum hpt (hE_summ.mul_left (3 / 8))
    ((hA_summ.add hT₁_summ).add hT₂_summ)
  rw [tsum_mul_left, (hA_summ.add hT₁_summ).tsum_add hT₂_summ,
    hA_summ.tsum_add hT₁_summ, hA_tsum, zero_add, hT₂_tsum, hT₁_tsum] at htsum_le
  have hfinal_eq : (2 / R ^ 2 * ∑' x : G, weight T R x * (f x) ^ 2) * M_μ +
      (2 / R ^ 2 * ∑' x : G, weight T R x * (f x) ^ 2) * M_μ =
      (3 / 8 : ℝ) * ((32 / 3 * M_μ / R ^ 2) * ∑' x : G, weight T R x * (f x) ^ 2) := by ring
  rw [hfinal_eq] at htsum_le
  refine ⟨hE_summ, ?_⟩
  linarith

/-! ### Part 4: Discrete Poincaré Inequality on `ball T r` -/

private lemma finset_variance_eq {α : Type*} (F : Finset α) (hF : F.Nonempty) (g : α → ℝ) :
    ∑ y ∈ F, ∑ z ∈ F, (g z - g y) ^ 2 =
      2 * (F.card : ℝ) * ∑ y ∈ F, (g y - (∑ z ∈ F, g z) / (F.card : ℝ)) ^ 2 := by
  have hcard : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hF).ne'
  have hL : ∑ y ∈ F, ∑ z ∈ F, (g z - g y) ^ 2 =
      2 * (F.card : ℝ) * (∑ y ∈ F, (g y) ^ 2) - 2 * (∑ y ∈ F, g y) ^ 2 := by
    have h1 : ∀ y ∈ F, ∑ z ∈ F, (g z - g y) ^ 2 =
        (∑ z ∈ F, (g z) ^ 2) - 2 * g y * (∑ z ∈ F, g z) + (F.card : ℝ) * (g y) ^ 2 := fun y _ => by
      have hexp : ∀ z ∈ F, (g z - g y) ^ 2 = (g z) ^ 2 - 2 * g y * g z + (g y) ^ 2 := fun z _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h2 : ∑ y ∈ F, 2 * g y * (∑ z ∈ F, g z) = 2 * (∑ y ∈ F, g y) ^ 2 := by
      have : ∀ y ∈ F, 2 * g y * (∑ z ∈ F, g z) = (2 * (∑ z ∈ F, g z)) * g y := fun y _ => by ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
      ring
    rw [h2]
    ring
  have hR : ∑ y ∈ F, (g y - (∑ z ∈ F, g z) / (F.card : ℝ)) ^ 2 =
      (∑ y ∈ F, (g y) ^ 2) - (∑ y ∈ F, g y) ^ 2 / (F.card : ℝ) := by
    let avg := (∑ z ∈ F, g z) / (F.card : ℝ)
    have hexp : ∀ y ∈ F, (g y - avg) ^ 2 = (g y) ^ 2 - 2 * avg * g y + avg ^ 2 := fun y _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    simp only [avg]
    field_simp [hcard]
    ring
  rw [hL, hR]
  field_simp [hcard]

private lemma list_take_succ_prod {G : Type*} [Group G] (w : List G) (k : ℕ) (hk : k < w.length) :
    (w.take (k + 1)).prod = (w.take k).prod * w[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.prod_append, List.prod_singleton]

private lemma wordLength_take_prod_le {G : Type*} [Group G] {T : Finset G}
    {w : List G} (hw : ∀ t ∈ w, t ∈ T) (k : ℕ) :
    wordLength T (w.take k).prod ≤ k := by
  have hsub : ∀ t ∈ w.take k, t ∈ T := fun t ht => hw t (List.mem_of_mem_take ht)
  exact (wordLength_le_of_word hsub).trans (List.length_take_le k w)

private lemma discrete_poincare {G : Type*} [Group G] [DecidableEq G] {T : Finset G}
    (hsym : ∀ t ∈ T, t⁻¹ ∈ T) (hgen : Subgroup.closure (T : Set G) = ⊤)
    (r : ℕ) (g : G → ℝ) :
    ∑ y ∈ ball T r, (g y - (∑ z ∈ ball T r, g z) / ((ball T r).card : ℝ)) ^ 2 ≤
      2 * (r : ℝ) ^ 2 * (((ball T (2 * r)).card : ℝ) / ((ball T r).card : ℝ)) *
        ∑ u ∈ ball T (3 * r), ∑ t ∈ T, (g (u * t) - g u) ^ 2 := by
  have hBr_ne : (ball T r).Nonempty := ⟨1, one_mem_ball hsym hgen r⟩
  have hBr_pos : (0 : ℝ) < ((ball T r).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBr_ne
  choose γ hγ_len hγ_mem hγ_prod using fun h : G => exists_minimal_word hsym hgen h
  have hdouble : ∑ y ∈ ball T r, ∑ z ∈ ball T r, (g z - g y) ^ 2 ≤
      ∑ y ∈ ball T r, ∑ h ∈ ball T (2 * r), (g (y * h) - g y) ^ 2 := by
    refine Finset.sum_le_sum fun y hy => ?_
    have hinj : Set.InjOn (fun z : G => y⁻¹ * z) (ball T r : Set G) := fun a _ b _ hab =>
      mul_left_cancel hab
    have hmaps : (ball T r).image (fun z => y⁻¹ * z) ⊆ ball T (2 * r) := by
      intro h hh
      rcases Finset.mem_image.mp hh with ⟨z, hz, rfl⟩
      rw [mem_ball_iff hsym hgen] at hy hz ⊢
      calc wordLength T (y⁻¹ * z)
          ≤ wordLength T y⁻¹ + wordLength T z := wordLength_mul_le hsym hgen y⁻¹ z
        _ = wordLength T y + wordLength T z := by rw [wordLength_inv hsym hgen]
        _ ≤ r + r := Nat.add_le_add hy hz
        _ = 2 * r := by ring
    have heq : ∑ z ∈ ball T r, (g z - g y) ^ 2 =
        ∑ h ∈ (ball T r).image (fun z => y⁻¹ * z), (g (y * h) - g y) ^ 2 := by
      rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      refine Finset.sum_congr rfl fun z _ => by simp
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => sq_nonneg _)
  have hstep : ∀ y ∈ ball T r, ∀ h ∈ ball T (2 * r),
      (g (y * h) - g y) ^ 2 ≤
        (2 * (r : ℝ)) * ∑ k ∈ Finset.range (γ h).length,
          (g (y * ((γ h).take (k + 1)).prod) - g (y * ((γ h).take k).prod)) ^ 2 := by
    intro y _ h hh
    have htele : g (y * h) - g y =
        ∑ k ∈ Finset.range (γ h).length,
          (g (y * ((γ h).take (k + 1)).prod) - g (y * ((γ h).take k).prod)) := by
      rw [Finset.sum_range_sub (fun k => g (y * ((γ h).take k).prod))]
      simp [List.take_length, hγ_prod h]
    rw [htele]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (γ h).length)
      (f := fun k => g (y * ((γ h).take (k + 1)).prod) - g (y * ((γ h).take k).prod))
    simp only [Finset.card_range] at hcs
    have hlen_le : ((γ h).length : ℝ) ≤ 2 * (r : ℝ) := by
      have : (γ h).length ≤ 2 * r := (hγ_len h).le.trans ((mem_ball_iff hsym hgen (2 * r) h).mp hh)
      exact_mod_cast this
    exact hcs.trans (mul_le_mul_of_nonneg_right hlen_le
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  let E_tot : ℝ := ∑ u ∈ ball T (3 * r), ∑ t ∈ T, (g (u * t) - g u) ^ 2
  have hE_nn : 0 ≤ E_tot := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbound_h : ∀ h ∈ ball T (2 * r),
      ∑ y ∈ ball T r, (g (y * h) - g y) ^ 2 ≤ (2 * (r : ℝ)) ^ 2 * E_tot := by
    intro h hh
    have hlen_le_nat : (γ h).length ≤ 2 * r :=
      (hγ_len h).le.trans ((mem_ball_iff hsym hgen (2 * r) h).mp hh)
    calc ∑ y ∈ ball T r, (g (y * h) - g y) ^ 2
        ≤ ∑ y ∈ ball T r, (2 * (r : ℝ)) * ∑ k ∈ Finset.range (γ h).length,
            (g (y * ((γ h).take (k + 1)).prod) - g (y * ((γ h).take k).prod)) ^ 2 :=
          Finset.sum_le_sum fun y hy => hstep y hy h hh
      _ = (2 * (r : ℝ)) * ∑ k ∈ Finset.range (γ h).length,
            ∑ y ∈ ball T r,
              (g (y * ((γ h).take (k + 1)).prod) - g (y * ((γ h).take k).prod)) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (2 * (r : ℝ)) * ∑ k ∈ Finset.range (γ h).length, E_tot := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          let p : G := ((γ h).take k).prod
          let t0 : G := (γ h)[k]
          have ht0 : t0 ∈ T := hγ_mem h t0 (List.getElem_mem hk)
          have hrew : ∀ y ∈ ball T r,
              (g (y * ((γ h).take (k + 1)).prod) - g (y * ((γ h).take k).prod)) ^ 2 =
                (g ((y * p) * t0) - g (y * p)) ^ 2 := fun y _ => by
            rw [list_take_succ_prod (γ h) k hk, mul_assoc]
          rw [Finset.sum_congr rfl hrew]
          have hinj : Set.InjOn (fun y : G => y * p) (ball T r : Set G) := fun a _ b _ hab =>
            mul_right_cancel hab
          have hmaps : (ball T r).image (fun y => y * p) ⊆ ball T (3 * r) := by
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
            rw [mem_ball_iff hsym hgen] at hy ⊢
            have hp : wordLength T p ≤ k := wordLength_take_prod_le (hγ_mem h) k
            calc wordLength T (y * p)
                ≤ wordLength T y + wordLength T p := wordLength_mul_le hsym hgen y p
              _ ≤ r + k := Nat.add_le_add hy hp
              _ ≤ r + 2 * r := by omega
              _ = 3 * r := by ring
          calc ∑ y ∈ ball T r, (g ((y * p) * t0) - g (y * p)) ^ 2
              = ∑ u ∈ (ball T r).image (fun y => y * p), (g (u * t0) - g u) ^ 2 := by
                rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
            _ ≤ ∑ u ∈ ball T (3 * r), (g (u * t0) - g u) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => sq_nonneg _)
            _ ≤ ∑ u ∈ ball T (3 * r), ∑ t ∈ T, (g (u * t) - g u) ^ 2 :=
                Finset.sum_le_sum fun u _ =>
                  Finset.single_le_sum (f := fun t => (g (u * t) - g u) ^ 2)
                    (fun _ _ => sq_nonneg _) ht0
      _ = (2 * (r : ℝ)) * (((γ h).length : ℝ) * E_tot) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (r : ℝ)) * ((2 * (r : ℝ)) * E_tot) := by
          have hlen_r : ((γ h).length : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hlen_le_nat
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen_r hE_nn) (by positivity)
      _ = (2 * (r : ℝ)) ^ 2 * E_tot := by ring
  have hmain : ∑ y ∈ ball T r, ∑ z ∈ ball T r, (g z - g y) ^ 2 ≤
      ((ball T (2 * r)).card : ℝ) * (2 * (r : ℝ)) ^ 2 * E_tot := by
    calc ∑ y ∈ ball T r, ∑ z ∈ ball T r, (g z - g y) ^ 2
        ≤ ∑ y ∈ ball T r, ∑ h ∈ ball T (2 * r), (g (y * h) - g y) ^ 2 := hdouble
      _ = ∑ h ∈ ball T (2 * r), ∑ y ∈ ball T r, (g (y * h) - g y) ^ 2 := Finset.sum_comm
      _ ≤ ∑ _h ∈ ball T (2 * r), (2 * (r : ℝ)) ^ 2 * E_tot :=
          Finset.sum_le_sum fun h hh => hbound_h h hh
      _ = ((ball T (2 * r)).card : ℝ) * (2 * (r : ℝ)) ^ 2 * E_tot := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [finset_variance_eq (ball T r) hBr_ne g] at hmain
  have hdiv := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * ((ball T r).card : ℝ))).mpr hmain
  calc ∑ y ∈ ball T r, (g y - (∑ z ∈ ball T r, g z) / ((ball T r).card : ℝ)) ^ 2
      ≤ ((ball T (2 * r)).card : ℝ) * (2 * (r : ℝ)) ^ 2 * E_tot / (2 * ((ball T r).card : ℝ)) := hdiv
    _ = 2 * (r : ℝ) ^ 2 * (((ball T (2 * r)).card : ℝ) / ((ball T r).card : ℝ)) * E_tot := by
        field_simp [hBr_pos.ne']

/-! ### Part 5: Maximal Separated Net, Covering, and Overlap Bounds -/

private lemma exists_separated_net {G : Type*} [Group G] [DecidableEq G] {T : Finset G}
    (hsym : ∀ t ∈ T, t⁻¹ ∈ T) (hgen : Subgroup.closure (T : Set G) = ⊤)
    (R_big s : ℕ) :
    ∃ P : Finset G,
      P ⊆ ball T R_big ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 2 * s < wordLength T (x⁻¹ * y)) ∧
      (∀ z ∈ ball T R_big, ∃ x ∈ P, wordLength T (x⁻¹ * z) ≤ 2 * s) := by
  let S_net : Finset (Finset G) :=
    (ball T R_big).powerset.filter (fun P => ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 2 * s < wordLength T (x⁻¹ * y))
  have hne : S_net.Nonempty := ⟨∅, by simp [S_net]⟩
  obtain ⟨P, hP_mem, hP_max⟩ := Finset.exists_max_image S_net Finset.card hne
  simp only [S_net, Finset.mem_filter, Finset.mem_powerset] at hP_mem
  refine ⟨P, hP_mem.1, hP_mem.2, ?_⟩
  intro z hz
  by_contra hno
  push Not at hno
  have hz_not : z ∉ P := fun hzp => by
    have hlt := hno z hzp
    simp [wordLength_one] at hlt
  have hP'_mem : insert z P ∈ S_net := by
    simp only [S_net, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset_iff.mpr ⟨hz, hP_mem.1⟩, ?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · have h1 := hno y hy'
        have hinv : (y⁻¹ * x)⁻¹ = x⁻¹ * y := by group
        rwa [← wordLength_inv hsym hgen, hinv] at h1
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hno x hx'
      · exact hP_mem.2 x hx' y hy' hxy
  have hle := hP_max (insert z P) hP'_mem
  rw [Finset.card_insert_of_notMem hz_not] at hle
  omega

private lemma net_card_mul_le {G : Type*} [Group G] [DecidableEq G] {T : Finset G}
    (hsym : ∀ t ∈ T, t⁻¹ ∈ T) (hgen : Subgroup.closure (T : Set G) = ⊤)
    {R_big s : ℕ} {P : Finset G}
    (hP_sub : P ⊆ ball T R_big)
    (hP_sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 2 * s < wordLength T (x⁻¹ * y)) :
    P.card * (ball T s).card ≤ (ball T (R_big + s)).card := by
  have hdisj : Set.PairwiseDisjoint (P : Set G) (fun x => (ball T s).image (fun a => x * a)) := by
    intro x hx y hy hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hzx hzy
    rcases Finset.mem_image.mp hzx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hzy with ⟨b, hb, hab⟩
    rw [mem_ball_iff hsym hgen] at ha hb
    have heq : x⁻¹ * y = a * b⁻¹ := by
      calc x⁻¹ * y = x⁻¹ * (y * b) * b⁻¹ := by group
        _ = x⁻¹ * (x * a) * b⁻¹ := by rw [hab]
        _ = a * b⁻¹ := by group
    have hle : wordLength T (x⁻¹ * y) ≤ 2 * s := by
      rw [heq]
      calc wordLength T (a * b⁻¹)
          ≤ wordLength T a + wordLength T b⁻¹ := wordLength_mul_le hsym hgen a b⁻¹
        _ = wordLength T a + wordLength T b := by rw [wordLength_inv hsym hgen]
        _ ≤ s + s := Nat.add_le_add ha hb
        _ = 2 * s := by ring
    exact (not_lt_of_ge hle) (hP_sep x hx y hy hxy)
  have hsub : P.biUnion (fun x => (ball T s).image (fun a => x * a)) ⊆ ball T (R_big + s) := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨x, hx, hza⟩
    rcases Finset.mem_image.mp hza with ⟨a, ha, rfl⟩
    rw [mem_ball_iff hsym hgen] at ha ⊢
    have hx_len : wordLength T x ≤ R_big := (mem_ball_iff hsym hgen R_big x).mp (hP_sub hx)
    exact (wordLength_mul_le hsym hgen x a).trans (Nat.add_le_add hx_len ha)
  have hcard_eq : (P.biUnion (fun x => (ball T s).image (fun a => x * a))).card =
      P.card * (ball T s).card := by
    rw [Finset.card_biUnion hdisj]
    have h1 : ∀ x ∈ P, ((ball T s).image (fun a => x * a)).card = (ball T s).card := fun x _ =>
      Finset.card_image_of_injective _ (mul_right_injective x)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
  rw [← hcard_eq]
  exact Finset.card_le_card hsub

private lemma net_overlap_card_le {G : Type*} [Group G] [DecidableEq G] {T : Finset G}
    (hsym : ∀ t ∈ T, t⁻¹ ∈ T) (hgen : Subgroup.closure (T : Set G) = ⊤)
    {s : ℕ} {P : Finset G}
    (hP_sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 2 * s < wordLength T (x⁻¹ * y))
    (u : G) :
    (P.filter (fun x => wordLength T (x⁻¹ * u) ≤ 6 * s)).card * (ball T s).card ≤
      (ball T (8 * s)).card := by
  let Pu := P.filter (fun x => wordLength T (x⁻¹ * u) ≤ 6 * s)
  have hdisj : Set.PairwiseDisjoint (Pu : Set G) (fun x => (ball T s).image (fun a => x * a)) := by
    intro x hx y hy hxy
    have hx' : x ∈ P := (Finset.mem_filter.mp hx).1
    have hy' : y ∈ P := (Finset.mem_filter.mp hy).1
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hzx hzy
    rcases Finset.mem_image.mp hzx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hzy with ⟨b, hb, hab⟩
    rw [mem_ball_iff hsym hgen] at ha hb
    have heq : x⁻¹ * y = a * b⁻¹ := by
      calc x⁻¹ * y = x⁻¹ * (y * b) * b⁻¹ := by group
        _ = x⁻¹ * (x * a) * b⁻¹ := by rw [hab]
        _ = a * b⁻¹ := by group
    have hle : wordLength T (x⁻¹ * y) ≤ 2 * s := by
      rw [heq]
      calc wordLength T (a * b⁻¹)
          ≤ wordLength T a + wordLength T b⁻¹ := wordLength_mul_le hsym hgen a b⁻¹
        _ = wordLength T a + wordLength T b := by rw [wordLength_inv hsym hgen]
        _ ≤ s + s := Nat.add_le_add ha hb
        _ = 2 * s := by ring
    exact (not_lt_of_ge hle) (hP_sep x hx' y hy' hxy)
  have hsub : Pu.biUnion (fun x => (ball T s).image (fun a => x * a)) ⊆
      (ball T (8 * s)).image (fun b => u * b) := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨x, hx, hza⟩
    rcases Finset.mem_image.mp hza with ⟨a, ha, rfl⟩
    have hxu : wordLength T (x⁻¹ * u) ≤ 6 * s := (Finset.mem_filter.mp hx).2
    have hux : wordLength T (u⁻¹ * x) ≤ 6 * s := by
      have hinv : (x⁻¹ * u)⁻¹ = u⁻¹ * x := by group
      rwa [← wordLength_inv hsym hgen, hinv] at hxu
    rw [mem_ball_iff hsym hgen] at ha
    refine Finset.mem_image.mpr ⟨u⁻¹ * (x * a), ?_, by group⟩
    rw [mem_ball_iff hsym hgen]
    calc wordLength T (u⁻¹ * (x * a))
        = wordLength T ((u⁻¹ * x) * a) := by rw [mul_assoc]
      _ ≤ wordLength T (u⁻¹ * x) + wordLength T a := wordLength_mul_le hsym hgen (u⁻¹ * x) a
      _ ≤ 6 * s + s := Nat.add_le_add hux ha
      _ ≤ 8 * s := by omega
  have hcard_L : (Pu.biUnion (fun x => (ball T s).image (fun a => x * a))).card =
      Pu.card * (ball T s).card := by
    rw [Finset.card_biUnion hdisj]
    have h1 : ∀ x ∈ Pu, ((ball T s).image (fun a => x * a)).card = (ball T s).card := fun x _ =>
      Finset.card_image_of_injective _ (mul_right_injective x)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
  have hcard_R : ((ball T (8 * s)).image (fun b => u * b)).card = (ball T (8 * s)).card :=
    Finset.card_image_of_injective _ (mul_right_injective u)
  rw [← hcard_L, ← hcard_R]
  exact Finset.card_le_card hsub

/-! ### Part 6: Matrix Simultaneous Diagonalization & Determinant Bounds -/

private lemma posDef_det_le_trace_pow {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) :
    A.det ≤ (A.trace) ^ N := by
  have hH : A.IsHermitian := hA.isHermitian
  rw [hH.det_eq_prod_eigenvalues, hH.trace_eq_sum_eigenvalues]
  have hpos : ∀ i : Fin N, 0 ≤ hH.eigenvalues i := fun i => (hA.eigenvalues_pos i).le
  calc ∏ i : Fin N, (hH.eigenvalues i : ℝ)
      ≤ ∏ _i : Fin N, (∑ j : Fin N, (hH.eigenvalues j : ℝ)) := by
        refine Finset.prod_le_prod (fun i _ => hpos i) (fun i _ => ?_)
        exact Finset.single_le_sum (f := fun j => hH.eigenvalues j) (fun j _ => hpos j) (mem_univ i)
    _ = (∑ j : Fin N, (hH.eigenvalues j : ℝ)) ^ N := by
        simp [Finset.prod_const]

private lemma posDef_det_mono_and_half_subspace {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) (hB : B.PosDef)
    (hle : ∀ c : Fin N → ℝ, c ⬝ᵥ (A *ᵥ c) ≤ c ⬝ᵥ (B *ᵥ c)) :
    A.det ≤ B.det ∧
    ∀ A₁ : ℝ, 1 < A₁ → B.det ≤ A₁ ^ N * A.det →
      ∃ W : Submodule ℝ (Fin N → ℝ),
        N ≤ 2 * Module.finrank ℝ W ∧
        ∀ c ∈ W, c ⬝ᵥ (B *ᵥ c) ≤ A₁ ^ 2 * (c ⬝ᵥ (A *ᵥ c)) := by
  have hHA : A.IsHermitian := hA.isHermitian
  have hHB : B.IsHermitian := hB.isHermitian
  let U : Matrix (Fin N) (Fin N) ℝ := (hHA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hU_mul : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hHA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  have hA_spec : A = U * diagonal hHA.eigenvalues * Uᵀ := by
    have h := hHA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  let d_inv : Fin N → ℝ := fun i => (Real.sqrt (hHA.eigenvalues i))⁻¹
  let S : Matrix (Fin N) (Fin N) ℝ := U * diagonal d_inv
  have hSAS : Sᵀ * A * S = 1 := by
    have hST : Sᵀ = diagonal d_inv * Uᵀ := by
      simp [S, Matrix.transpose_mul, Matrix.diagonal_transpose]
    rw [hST, hA_spec]
    calc diagonal d_inv * Uᵀ * (U * diagonal hHA.eigenvalues * Uᵀ) * (U * diagonal d_inv)
        = diagonal d_inv * (Uᵀ * U) * diagonal hHA.eigenvalues * (Uᵀ * U) * diagonal d_inv := by
          simp only [Matrix.mul_assoc]
      _ = diagonal d_inv * diagonal hHA.eigenvalues * diagonal d_inv := by
          rw [hU_mul, Matrix.mul_one, Matrix.mul_one]
      _ = diagonal (fun i => d_inv i * hHA.eigenvalues i * d_inv i) := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      _ = diagonal (fun _ => (1 : ℝ)) := by
          congr 1; ext i
          have hpos : 0 < hHA.eigenvalues i := hA.eigenvalues_pos i
          have hsq : Real.sqrt (hHA.eigenvalues i) * Real.sqrt (hHA.eigenvalues i) =
              hHA.eigenvalues i := Real.mul_self_sqrt hpos.le
          have hne : Real.sqrt (hHA.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          simp only [d_inv]
          field_simp [hne]
          linarith
      _ = 1 := Matrix.diagonal_one
  have hdetA_pos : 0 < A.det := hA.det_pos
  have hdetS_sq : S.det ^ 2 * A.det = 1 := by
    have h := congrArg Matrix.det hSAS
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    nlinarith
  have hdetS_ne : S.det ≠ 0 := by
    intro h0; rw [h0] at hdetS_sq; norm_num at hdetS_sq
  let M : Matrix (Fin N) (Fin N) ℝ := Sᵀ * B * S
  have hHM : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hBT : Bᵀ = B := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hHB.eq
    rw [hBT]
  have hquad_A : ∀ y : Fin N → ℝ, (S *ᵥ y) ⬝ᵥ (A *ᵥ (S *ᵥ y)) = y ⬝ᵥ y := fun y => by
    calc (S *ᵥ y) ⬝ᵥ (A *ᵥ (S *ᵥ y))
        = (A *ᵥ (S *ᵥ y)) ⬝ᵥ (S *ᵥ y) := dotProduct_comm _ _
      _ = ((A *ᵥ (S *ᵥ y)) ᵥ* S) ⬝ᵥ y := Matrix.dotProduct_mulVec _ _ _
      _ = (Sᵀ *ᵥ (A *ᵥ (S *ᵥ y))) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
      _ = y ⬝ᵥ (Sᵀ *ᵥ (A *ᵥ (S *ᵥ y))) := dotProduct_comm _ _
      _ = y ⬝ᵥ ((Sᵀ * A * S) *ᵥ y) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = y ⬝ᵥ y := by rw [hSAS, Matrix.one_mulVec]
  have hquad_B : ∀ y : Fin N → ℝ, (S *ᵥ y) ⬝ᵥ (B *ᵥ (S *ᵥ y)) = y ⬝ᵥ (M *ᵥ y) := fun y => by
    calc (S *ᵥ y) ⬝ᵥ (B *ᵥ (S *ᵥ y))
        = (B *ᵥ (S *ᵥ y)) ⬝ᵥ (S *ᵥ y) := dotProduct_comm _ _
      _ = ((B *ᵥ (S *ᵥ y)) ᵥ* S) ⬝ᵥ y := Matrix.dotProduct_mulVec _ _ _
      _ = (Sᵀ *ᵥ (B *ᵥ (S *ᵥ y))) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
      _ = y ⬝ᵥ (Sᵀ *ᵥ (B *ᵥ (S *ᵥ y))) := dotProduct_comm _ _
      _ = y ⬝ᵥ (M *ᵥ y) := by simp only [M, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hM_ge : ∀ y : Fin N → ℝ, y ⬝ᵥ y ≤ y ⬝ᵥ (M *ᵥ y) := fun y => by
    rw [← hquad_A y, ← hquad_B y]
    exact hle (S *ᵥ y)
  let μ_eig : Fin N → ℝ := hHM.eigenvalues
  let v : Fin N → (Fin N → ℝ) := fun i => ⇑(hHM.eigenvectorBasis i)
  have horth : ∀ i j : Fin N, v i ⬝ᵥ v j = if i = j then 1 else 0 := fun i j => by
    have h1 := hHM.eigenvectorBasis.orthonormal
    by_cases hij : i = j
    · subst hij
      have h2 : inner ℝ (hHM.eigenvectorBasis i) (hHM.eigenvectorBasis i) = 1 := by
        rw [real_inner_self_eq_norm_sq, h1.1 i, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h2
      simpa [v] using h2
    · have h2 : inner ℝ (hHM.eigenvectorBasis i) (hHM.eigenvectorBasis j) = 0 := h1.2 hij
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h2
      simpa [v, hij] using h2
  have hμ_ge_one : ∀ i : Fin N, 1 ≤ μ_eig i := fun i => by
    have hnorm : v i ⬝ᵥ v i = 1 := by simp [horth]
    have heig : μ_eig i = v i ⬝ᵥ (M *ᵥ v i) := by
      simpa [μ_eig, v] using hHM.eigenvalues_eq i
    rw [heig, ← hnorm]
    exact hM_ge (v i)
  have hdetM : M.det = B.det / A.det := by
    have h1 : M.det = S.det ^ 2 * B.det := by
      simp only [M, Matrix.det_mul, Matrix.det_transpose]
      ring
    rw [h1]
    have h2 : S.det ^ 2 = A.det⁻¹ := eq_inv_of_mul_eq_one_left hdetS_sq
    rw [h2, inv_mul_eq_div]
  have hprod_μ : ∏ i : Fin N, μ_eig i = B.det / A.det := by
    rw [← hdetM]
    simpa [μ_eig] using (hHM.det_eq_prod_eigenvalues).symm
  have hdet_mono : A.det ≤ B.det := by
    have hprod_ge : 1 ≤ ∏ i : Fin N, μ_eig i := by
      calc (1 : ℝ) = ∏ _i : Fin N, (1 : ℝ) := by simp
        _ ≤ ∏ i : Fin N, μ_eig i :=
            Finset.prod_le_prod (fun _ _ => zero_le_one) (fun i _ => hμ_ge_one i)
    rw [hprod_μ, one_le_div hdetA_pos] at hprod_ge
    exact hprod_ge
  refine ⟨hdet_mono, ?_⟩
  intro A₁ hA₁ hratio
  have hprod_le : ∏ i : Fin N, μ_eig i ≤ A₁ ^ N := by
    rw [hprod_μ, div_le_iff₀ hdetA_pos]
    exact hratio
  let I : Finset (Fin N) := Finset.univ.filter (fun i => μ_eig i ≤ A₁ ^ 2)
  have hI_card : N ≤ 2 * I.card := by
    have hcomp_prod : (A₁ ^ 2) ^ (Iᶜ).card ≤ ∏ i ∈ Iᶜ, μ_eig i := by
      calc (A₁ ^ 2) ^ (Iᶜ).card
          = ∏ _i ∈ Iᶜ, A₁ ^ 2 := by simp [Finset.prod_const]
        _ ≤ ∏ i ∈ Iᶜ, μ_eig i := by
            refine Finset.prod_le_prod (fun _ _ => by positivity) (fun i hi => ?_)
            simp only [I, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
              not_le] at hi
            exact hi.le
    have hsub_prod : ∏ i ∈ Iᶜ, μ_eig i ≤ ∏ i : Fin N, μ_eig i := by
      rw [← Finset.prod_compl_mul_prod I μ_eig]
      have h1 : 1 ≤ ∏ i ∈ I, μ_eig i := by
        calc (1 : ℝ) = ∏ _i ∈ I, (1 : ℝ) := by simp
          _ ≤ ∏ i ∈ I, μ_eig i :=
              Finset.prod_le_prod (fun _ _ => zero_le_one) (fun i _ => hμ_ge_one i)
      have h2 : 0 ≤ ∏ i ∈ Iᶜ, μ_eig i := Finset.prod_nonneg fun i _ => by linarith [hμ_ge_one i]
      nlinarith
    have hpow : A₁ ^ (2 * (Iᶜ).card) ≤ A₁ ^ N := by
      rw [pow_mul]
      exact hcomp_prod.trans (hsub_prod.trans hprod_le)
    have hexp_le : 2 * (Iᶜ).card ≤ N := (pow_le_pow_iff_right₀ hA₁).mp hpow
    have hsum_card : I.card + (Iᶜ).card = N := by
      simp [Finset.card_add_card_compl]
    omega
  let e : I → (Fin N → ℝ) := fun i => S *ᵥ v i.1
  let W : Submodule ℝ (Fin N → ℝ) := Submodule.span ℝ (Set.range e)
  have hS_ker : LinearMap.ker S.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    have hy' : S *ᵥ y = 0 := hy
    have h1 : (Sᵀ * A) *ᵥ (S *ᵥ y) = 0 := by rw [hy', Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, hSAS, Matrix.one_mulVec] at h1
    exact h1
  have hv_lin : LinearIndependent ℝ v := by
    have hli := hHM.eigenvectorBasis.toBasis.linearIndependent
    have heq : v = (EuclideanSpace.equiv (Fin N) ℝ).toLinearEquiv ∘ ⇑hHM.eigenvectorBasis := by
      ext i j; rfl
    rw [heq]
    exact hli.map' (EuclideanSpace.equiv (Fin N) ℝ).toLinearEquiv.toLinearMap
      (EuclideanSpace.equiv (Fin N) ℝ).toLinearEquiv.ker
  have he_lin : LinearIndependent ℝ e := by
    have h1 : LinearIndependent ℝ (fun i : I => v i.1) := hv_lin.comp Subtype.val Subtype.val_injective
    have heq : e = S.mulVecLin ∘ (fun i : I => v i.1) := by ext i j; rfl
    rw [heq]
    exact h1.map' S.mulVecLin hS_ker
  have hW_rank : Module.finrank ℝ W = I.card := by
    rw [finrank_span_eq_card he_lin, Fintype.card_coe]
  refine ⟨W, hW_rank ▸ hI_card, ?_⟩
  intro c hc
  rw [Submodule.mem_span_range_iff_exists_fun] at hc
  obtain ⟨α, rfl⟩ := hc
  let y : Fin N → ℝ := ∑ i : I, α i • v i.1
  have hc_eq : (∑ i : I, α i • e i) = S *ᵥ y := by
    simp only [y, e, Matrix.mulVec_sum, Matrix.mulVec_smul]
  rw [hc_eq, hquad_A y, hquad_B y]
  have hMy : M *ᵥ y = ∑ i : I, (α i * μ_eig i.1) • v i.1 := by
    simp only [y, Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heig : M *ᵥ v i.1 = μ_eig i.1 • v i.1 := by
      simpa [v, μ_eig] using hHM.mulVec_eigenvectorBasis i.1
    rw [heig, smul_smul]
  have hyy : y ⬝ᵥ y = ∑ i : I, (α i) ^ 2 := by
    simp only [y, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [horth i.1 i.1, if_pos rfl]; ring
    · intro j _ hji
      have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
      rw [horth j.1 i.1, if_neg hne]; ring
    · intro hi; exact absurd (mem_univ i) hi
  have hyMy : y ⬝ᵥ (M *ᵥ y) = ∑ i : I, μ_eig i.1 * (α i) ^ 2 := by
    rw [hMy]
    simp only [y, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [horth i.1 i.1, if_pos rfl]; ring
    · intro j _ hji
      have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
      rw [horth j.1 i.1, if_neg hne]; ring
    · intro hi; exact absurd (mem_univ i) hi
  rw [hyy, hyMy, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi_le : μ_eig i.1 ≤ A₁ ^ 2 := (Finset.mem_filter.mp i.2).2
  exact mul_le_mul_of_nonneg_right hi_le (sq_nonneg (α i))

/-! ### Part 7: Simultaneous Doubling Scale Pigeonhole Lemma -/

private lemma prod_div_shift_le {g : ℕ → ℝ} (hg_pos : ∀ k, 0 < g k) (hg_mono : Monotone g)
    (m₀ L p : ℕ) :
    ∏ m ∈ Finset.Ico m₀ (m₀ + L), (g (m + p) / g m) ≤ (g (m₀ + L + p) / g m₀) ^ p := by
  rw [Finset.prod_div_distrib]
  have hshift : ∏ m ∈ Finset.Ico m₀ (m₀ + L), g (m + p) =
      ∏ k ∈ Finset.Ico (m₀ + p) (m₀ + L + p), g k := by
    refine Finset.prod_bij (fun m _ => m + p) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Ico] at hm ⊢; omega
    · intro a _ b _ hab; omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact ⟨k - p, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro m _; rfl
  rw [hshift]
  have hden_pos : 0 < ∏ m ∈ Finset.Ico m₀ (m₀ + L), g m :=
    Finset.prod_pos fun m _ => hg_pos m
  have hg0_pos : 0 < (g m₀) ^ p := pow_pos (hg_pos m₀) p
  rw [div_pow, div_le_div_iff₀ hden_pos hg0_pos]
  have hL_split : (∏ k ∈ Finset.Ico m₀ (m₀ + p), g k) *
        (∏ k ∈ Finset.Ico (m₀ + p) (m₀ + L + p), g k) =
      (∏ k ∈ Finset.Ico m₀ (m₀ + L), g k) *
        (∏ k ∈ Finset.Ico (m₀ + L) (m₀ + L + p), g k) := by
    rw [Finset.prod_Ico_consecutive g (by omega : m₀ ≤ m₀ + p) (by omega : m₀ + p ≤ m₀ + L + p),
      Finset.prod_Ico_consecutive g (by omega : m₀ ≤ m₀ + L) (by omega : m₀ + L ≤ m₀ + L + p)]
  have hlow : (g m₀) ^ p ≤ ∏ k ∈ Finset.Ico m₀ (m₀ + p), g k := by
    calc (g m₀) ^ p = ∏ _k ∈ Finset.Ico m₀ (m₀ + p), g m₀ := by
          simp [Finset.prod_const, Nat.card_Ico]
      _ ≤ ∏ k ∈ Finset.Ico m₀ (m₀ + p), g k :=
          Finset.prod_le_prod (fun _ _ => (hg_pos m₀).le) (fun k hk =>
            hg_mono (Finset.mem_Ico.mp hk).1)
  have hhigh : ∏ k ∈ Finset.Ico (m₀ + L) (m₀ + L + p), g k ≤ (g (m₀ + L + p)) ^ p := by
    calc ∏ k ∈ Finset.Ico (m₀ + L) (m₀ + L + p), g k
        ≤ ∏ _k ∈ Finset.Ico (m₀ + L) (m₀ + L + p), g (m₀ + L + p) :=
          Finset.prod_le_prod (fun k _ => (hg_pos k).le) (fun k hk =>
            hg_mono (Finset.mem_Ico.mp hk).2.le)
      _ = (g (m₀ + L + p)) ^ p := by simp [Finset.prod_const, Nat.card_Ico]
  have h1 : (∏ k ∈ Finset.Ico (m₀ + p) (m₀ + L + p), g k) * (g m₀) ^ p ≤
      (∏ k ∈ Finset.Ico m₀ (m₀ + p), g k) * (∏ k ∈ Finset.Ico (m₀ + p) (m₀ + L + p), g k) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hlow (Finset.prod_nonneg fun k _ => (hg_pos k).le)
  have h2 : (∏ k ∈ Finset.Ico m₀ (m₀ + L), g k) * (∏ k ∈ Finset.Ico (m₀ + L) (m₀ + L + p), g k) ≤
      (g (m₀ + L + p)) ^ p * (∏ k ∈ Finset.Ico m₀ (m₀ + L), g k) := by
    rw [mul_comm (g (m₀ + L + p) ^ p)]
    exact mul_le_mul_of_nonneg_left hhigh hden_pos.le
  exact h1.trans (hL_split.le.trans h2)

private lemma bad_scale_card_bound {g : ℕ → ℝ} (hg_pos : ∀ k, 0 < g k) (hg_mono : Monotone g)
    {C₀ : ℝ} {α : ℕ} (_hC₀ : 0 < C₀) (hα : 1 ≤ α)
    (hgrowth : ∀ k, g k ≤ C₀ * (2 : ℝ) ^ (α * k))
    (m₀ p : ℕ) (hp : 1 ≤ p) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
      7 * ((Finset.Ico m₀ (m₀ + L)).filter (fun m => (2 : ℝ) ^ (7 * p * α) * g m < g (m + p))).card ≤
        2 * L := by
  let K_const : ℝ := (C₀ / g m₀) ^ p * (2 : ℝ) ^ (p * α * (m₀ + p))
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt K_const
  refine ⟨L₀, fun L hL => ?_⟩
  let Bad := (Finset.Ico m₀ (m₀ + L)).filter (fun m => (2 : ℝ) ^ (7 * p * α) * g m < g (m + p))
  have hBad_prod : ((2 : ℝ) ^ (7 * p * α)) ^ Bad.card ≤
      ∏ m ∈ Finset.Ico m₀ (m₀ + L), (g (m + p) / g m) := by
    have h1 : ((2 : ℝ) ^ (7 * p * α)) ^ Bad.card ≤ ∏ m ∈ Bad, (g (m + p) / g m) := by
      calc ((2 : ℝ) ^ (7 * p * α)) ^ Bad.card
          = ∏ _m ∈ Bad, (2 : ℝ) ^ (7 * p * α) := by simp [Finset.prod_const]
        _ ≤ ∏ m ∈ Bad, (g (m + p) / g m) := by
            refine Finset.prod_le_prod (fun _ _ => by positivity) (fun m hm => ?_)
            have hlt : (2 : ℝ) ^ (7 * p * α) * g m < g (m + p) := (Finset.mem_filter.mp hm).2
            exact ((le_div_iff₀ (hg_pos m)).mpr hlt.le)
    have h2 : ∏ m ∈ Bad, (g (m + p) / g m) ≤ ∏ m ∈ Finset.Ico m₀ (m₀ + L), (g (m + p) / g m) := by
      rw [← Finset.prod_sdiff (Finset.filter_subset (fun m => (2 : ℝ) ^ (7 * p * α) * g m < g (m + p))
        (Finset.Ico m₀ (m₀ + L)))]
      have hge1 : 1 ≤ ∏ m ∈ Finset.Ico m₀ (m₀ + L) \ Bad, (g (m + p) / g m) := by
        calc (1 : ℝ) = ∏ _m ∈ Finset.Ico m₀ (m₀ + L) \ Bad, (1 : ℝ) := by simp
          _ ≤ ∏ m ∈ Finset.Ico m₀ (m₀ + L) \ Bad, (g (m + p) / g m) :=
              Finset.prod_le_prod (fun _ _ => zero_le_one) (fun m _ =>
                (one_le_div (hg_pos m)).mpr (hg_mono (Nat.le_add_right m p)))
      have hnn : 0 ≤ ∏ m ∈ Bad, (g (m + p) / g m) :=
        Finset.prod_nonneg fun m _ => div_nonneg (hg_pos _).le (hg_pos _).le
      nlinarith
    exact h1.trans h2
  have hupper : (g (m₀ + L + p) / g m₀) ^ p ≤ K_const * (2 : ℝ) ^ (p * α * L) := by
    have h1 : g (m₀ + L + p) / g m₀ ≤ (C₀ / g m₀) * (2 : ℝ) ^ (α * (m₀ + L + p)) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hgrowth (m₀ + L + p)) (hg_pos m₀).le
    calc (g (m₀ + L + p) / g m₀) ^ p
        ≤ ((C₀ / g m₀) * (2 : ℝ) ^ (α * (m₀ + L + p))) ^ p :=
          pow_le_pow_left₀ (div_nonneg (hg_pos _).le (hg_pos _).le) h1 p
      _ = (C₀ / g m₀) ^ p * (2 : ℝ) ^ (α * (m₀ + L + p) * p) := by rw [mul_pow, ← pow_mul]
      _ = (C₀ / g m₀) ^ p * (2 : ℝ) ^ (p * α * (m₀ + p) + p * α * L) := by
          congr 2; ring
      _ = K_const * (2 : ℝ) ^ (p * α * L) := by rw [pow_add]; simp only [K_const]; ring
  have hK_le : K_const ≤ (2 : ℝ) ^ (p * α * L) := by
    have h1 : (L : ℝ) ≤ (2 : ℝ) ^ L := by
      exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
    have h2 : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (p * α * L) := by
      apply pow_le_pow_right₀ (by norm_num)
      have hpa : 1 ≤ p * α := Nat.mul_pos hp hα
      nlinarith
    have hL0_le : (L₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    exact hL₀.le.trans (hL0_le.trans (h1.trans h2))
  have htotal : (2 : ℝ) ^ (7 * p * α * Bad.card) ≤ (2 : ℝ) ^ (2 * p * α * L) := by
    calc (2 : ℝ) ^ (7 * p * α * Bad.card)
        = ((2 : ℝ) ^ (7 * p * α)) ^ Bad.card := by rw [← pow_mul]
      _ ≤ ∏ m ∈ Finset.Ico m₀ (m₀ + L), (g (m + p) / g m) := hBad_prod
      _ ≤ (g (m₀ + L + p) / g m₀) ^ p := prod_div_shift_le hg_pos hg_mono m₀ L p
      _ ≤ K_const * (2 : ℝ) ^ (p * α * L) := hupper
      _ ≤ (2 : ℝ) ^ (p * α * L) * (2 : ℝ) ^ (p * α * L) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = (2 : ℝ) ^ (2 * p * α * L) := by rw [← pow_add]; congr 1; ring
  have hexp : 7 * p * α * Bad.card ≤ 2 * p * α * L :=
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp htotal
  have hpa_pos : 0 < p * α := Nat.mul_pos hp hα
  nlinarith

/-! ### Part 8: Modular Gram Matrix, Mass Concentration, and Uniform Dimension Bound -/

private lemma harmonicFunctions_submodule {G : Type*} [Group G] (T : Finset G) (μ : G → ℝ) :
    ∃ H : Submodule ℝ (G → ℝ), (H : Set (G → ℝ)) = harmonicFunctions T μ := by
  refine ⟨{
    carrier := harmonicFunctions T μ
    zero_mem' := ⟨fun x => by simp [hasSum_zero], 1, zero_lt_one, fun x => by
      simp only [Pi.zero_apply, abs_zero]; positivity⟩
    add_mem' := fun {f g} hf hg => by
      obtain ⟨hf_h, Cf, hCf_pos, hCf⟩ := hf
      obtain ⟨hg_h, Cg, hCg_pos, hCg⟩ := hg
      refine ⟨fun x => ?_, Cf + Cg, add_pos hCf_pos hCg_pos, fun x => ?_⟩
      · have h := (hf_h x).add (hg_h x)
        simpa [Pi.add_apply, mul_add] using h
      · simp only [Pi.add_apply]
        calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
          _ ≤ Cf * (1 + (wordLength T x : ℝ)) + Cg * (1 + (wordLength T x : ℝ)) :=
            add_le_add (hCf x) (hCg x)
          _ = (Cf + Cg) * (1 + (wordLength T x : ℝ)) := by ring
    smul_mem' := fun c {f} hf => by
      obtain ⟨hf_h, Cf, hCf_pos, hCf⟩ := hf
      refine ⟨fun x => ?_, (|c| + 1) * Cf, by positivity, fun x => ?_⟩
      · have h := (hf_h x).mul_left c
        have heq : (fun s => c * (μ s * f (x * s))) = fun s => μ s * ((c • f) (x * s)) := by
          ext s; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [heq] at h
        simpa [Pi.smul_apply, smul_eq_mul] using h
      · simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
        calc |c| * |f x|
            ≤ (|c| + 1) * (Cf * (1 + (wordLength T x : ℝ))) :=
              mul_le_mul (by linarith) (hCf x) (abs_nonneg _) (by positivity)
          _ = (|c| + 1) * Cf * (1 + (wordLength T x : ℝ)) := by ring
  }, rfl⟩

private lemma finiteDimensional_of_linIndep_bound {M : Type*} [AddCommGroup M] [Module ℝ M]
    {N₀ : ℕ} (hbound : ∀ v : Fin (N₀ + 1) → M, ¬ LinearIndependent ℝ v) :
    FiniteDimensional ℝ M := by
  let b := Module.Basis.ofVectorSpace ℝ M
  have hfin : Finite (Module.Basis.ofVectorSpaceIndex ℝ M) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let e : Fin (N₀ + 1) ↪ Module.Basis.ofVectorSpaceIndex ℝ M :=
      (⟨Fin.val, Fin.val_injective⟩ : Fin (N₀ + 1) ↪ ℕ).trans (Infinite.natEmbedding _)
    exact hbound (b ∘ e) (b.linearIndependent.comp e e.injective)
  have : Fintype (Module.Basis.ofVectorSpaceIndex ℝ M) := Fintype.ofFinite _
  exact Module.Finite.of_basis b

private lemma gram_matrix_properties {G : Type} [Group G] [DecidableEq G]
    {T : Finset G} {μ : G → ℝ} {d N : ℕ} (hN_pos : 1 ≤ N)
    {C_b : ℝ} (hCb_pos : 0 < C_b)
    (hCb : ∀ R : ℝ, 1 ≤ R →
      Summable (fun x : G => weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2) ∧
      (∑' x : G, weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2) ≤ C_b * R ^ (d + 2 + 2))
    {f : Fin N → G → ℝ} (hf_harm : ∀ i, f i ∈ harmonicFunctions T μ)
    (hf_li : LinearIndependent ℝ f) :
    ∃ (Gmat : ℝ → Matrix (Fin N) (Fin N) ℝ) (C_tr : ℝ),
      0 < C_tr ∧
      (∀ R, 1 ≤ R → (Gmat R).PosDef) ∧
      (∀ R, 1 ≤ R → ∀ c : Fin N → ℝ,
        Summable (fun x : G => weight T R x * (∑ i : Fin N, c i * f i x) ^ 2) ∧
        c ⬝ᵥ (Gmat R *ᵥ c) = ∑' x : G, weight T R x * (∑ i : Fin N, c i * f i x) ^ 2) ∧
      (∀ {R₁ R₂ : ℝ}, 1 ≤ R₁ → R₁ ≤ R₂ →
        ∀ c : Fin N → ℝ, c ⬝ᵥ (Gmat R₁ *ᵥ c) ≤ c ⬝ᵥ (Gmat R₂ *ᵥ c)) ∧
      (∀ k : ℕ, (Gmat ((2 : ℝ) ^ k)).det ≤ C_tr ^ N * (2 : ℝ) ^ (N * (d + 4) * k)) := by
  choose _ Cf hCf_pos hCf using hf_harm
  let C_tr : ℝ := (∑ i : Fin N, (Cf i) ^ 2) * C_b
  have hCtr_pos : 0 < C_tr := by
    have hsum_pos : 0 < ∑ i : Fin N, (Cf i) ^ 2 :=
      Finset.sum_pos (fun i _ => sq_pos_of_pos (hCf_pos i)) ⟨⟨0, hN_pos⟩, mem_univ _⟩
    exact mul_pos hsum_pos hCb_pos
  have hprod_summ : ∀ (R : ℝ), 1 ≤ R → ∀ i j : Fin N,
      Summable (fun x : G => weight T R x * f i x * f j x) := fun R hR i j => by
    have hw2 := (hCb R hR).1
    refine Summable.of_abs ?_
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => ?_)
      (hw2.mul_left (Cf i * Cf j))
    have hi : |f i x| ≤ Cf i * ((wordLength T x + 1 : ℕ) : ℝ) := by
      have := hCf i x; push_cast; linarith
    have hj : |f j x| ≤ Cf j * ((wordLength T x + 1 : ℕ) : ℝ) := by
      have := hCf j x; push_cast; linarith
    have habs : |weight T R x * f i x * f j x| = weight T R x * |f i x| * |f j x| := by
      rw [abs_mul, abs_mul, abs_of_pos (weight_pos T R x)]
    rw [habs]
    have hmul : |f i x| * |f j x| ≤ Cf i * Cf j * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2 := by
      calc |f i x| * |f j x|
          ≤ (Cf i * ((wordLength T x + 1 : ℕ) : ℝ)) * (Cf j * ((wordLength T x + 1 : ℕ) : ℝ)) :=
            mul_le_mul hi hj (abs_nonneg _) (mul_nonneg (hCf_pos i).le (Nat.cast_nonneg _))
        _ = Cf i * Cf j * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2 := by ring
    calc weight T R x * |f i x| * |f j x|
        = weight T R x * (|f i x| * |f j x|) := by ring
      _ ≤ weight T R x * (Cf i * Cf j * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (weight_pos T R x).le
      _ = Cf i * Cf j * (weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2) := by ring
  let Gmat : ℝ → Matrix (Fin N) (Fin N) ℝ := fun R =>
    Matrix.of fun i j => ∑' x : G, weight T R x * f i x * f j x
  have hfc_sq_summ : ∀ (R : ℝ), 1 ≤ R → ∀ c : Fin N → ℝ,
      Summable (fun x : G => weight T R x * (∑ i : Fin N, c i * f i x) ^ 2) := fun R hR c => by
    have heq : (fun x : G => weight T R x * (∑ i : Fin N, c i * f i x) ^ 2) =
        fun x => ∑ i : Fin N, ∑ j : Fin N, (c i * c j) * (weight T R x * f i x * f j x) := by
      ext x
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    exact summable_sum fun i _ => summable_sum fun j _ => (hprod_summ R hR i j).mul_left _
  have hquad_eq : ∀ (R : ℝ), 1 ≤ R → ∀ c : Fin N → ℝ,
      c ⬝ᵥ (Gmat R *ᵥ c) = ∑' x : G, weight T R x * (∑ i : Fin N, c i * f i x) ^ 2 := fun R hR c => by
    have h1 : c ⬝ᵥ (Gmat R *ᵥ c) =
        ∑ i : Fin N, ∑ j : Fin N, (c i * c j) * (∑' x : G, weight T R x * f i x * f j x) := by
      simp only [dotProduct, Matrix.mulVec, Gmat, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    have h2 : ∑ i : Fin N, ∑ j : Fin N, (c i * c j) * (∑' x : G, weight T R x * f i x * f j x) =
        ∑ i : Fin N, ∑ j : Fin N, ∑' x : G, (c i * c j) * (weight T R x * f i x * f j x) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [tsum_mul_left]
    rw [h2]
    have h3 : (∑ i : Fin N, ∑ j : Fin N, ∑' x : G, (c i * c j) * (weight T R x * f i x * f j x)) =
        ∑' x : G, ∑ i : Fin N, ∑ j : Fin N, (c i * c j) * (weight T R x * f i x * f j x) := by
      rw [Summable.tsum_finsetSum (fun i _ => summable_sum fun j _ => (hprod_summ R hR i j).mul_left _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Summable.tsum_finsetSum (fun j _ => (hprod_summ R hR i j).mul_left _)]
    rw [h3]
    congr 1; ext x
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hG_posDef : ∀ (R : ℝ), 1 ≤ R → (Gmat R).PosDef := fun R hR => by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun c hc => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      simp only [Gmat, Matrix.transpose_apply, Matrix.of_apply]
      congr 1; ext x; ring
    · simp only [star_trivial]
      rw [hquad_eq R hR c]
      have hne : (fun x : G => ∑ i : Fin N, c i * f i x) ≠ 0 := fun h0 => by
        have hsum0 : ∑ i : Fin N, c i • f i = 0 := by
          ext x; simpa using congrFun h0 x
        have hzero := (linearIndependent_iff'.mp hf_li) Finset.univ c hsum0
        apply hc; ext i; exact hzero i (mem_univ i)
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
      have hterm_pos : 0 < weight T R x₀ * (∑ i : Fin N, c i * f i x₀) ^ 2 :=
        mul_pos (weight_pos T R x₀) (sq_pos_of_ne_zero hx₀)
      exact lt_of_lt_of_le hterm_pos
        ((hfc_sq_summ R hR c).le_tsum x₀ (fun x _ => mul_nonneg (weight_pos T R x).le (sq_nonneg _)))
  have hG_le : ∀ {R₁ R₂ : ℝ}, 1 ≤ R₁ → R₁ ≤ R₂ →
      ∀ c : Fin N → ℝ, c ⬝ᵥ (Gmat R₁ *ᵥ c) ≤ c ⬝ᵥ (Gmat R₂ *ᵥ c) := fun {R₁ R₂} hR₁ hle c => by
    have hR₂ : 1 ≤ R₂ := hR₁.trans hle
    rw [hquad_eq R₁ hR₁ c, hquad_eq R₂ hR₂ c]
    exact Summable.tsum_le_tsum
      (fun x => mul_le_mul_of_nonneg_right
        (weight_mono_R T (lt_of_lt_of_le zero_lt_one hR₁) hle x) (sq_nonneg _))
      (hfc_sq_summ R₁ hR₁ c) (hfc_sq_summ R₂ hR₂ c)
  refine ⟨Gmat, C_tr, hCtr_pos, hG_posDef, fun R hR c => ⟨hfc_sq_summ R hR c, hquad_eq R hR c⟩,
    fun hR₁ hle c => hG_le hR₁ hle c, fun k => ?_⟩
  let R : ℝ := (2 : ℝ) ^ k
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have htr : (Gmat R).trace ≤ C_tr * R ^ (d + 4) := by
    have hdiag : ∀ i : Fin N, Gmat R i i ≤ (Cf i) ^ 2 * (C_b * R ^ (d + 4)) := fun i => by
      simp only [Gmat, Matrix.of_apply]
      have h1 : ∀ x : G, weight T R x * f i x * f i x ≤
          (Cf i) ^ 2 * (weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2) := fun x => by
        have hfx : (f i x) ^ 2 ≤ (Cf i) ^ 2 * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2 := by
          have hle1 : |f i x| ≤ Cf i * ((wordLength T x + 1 : ℕ) : ℝ) := by
            have := hCf i x; push_cast; linarith
          rw [← sq_abs (f i x)]
          nlinarith [abs_nonneg (f i x)]
        have hrew : weight T R x * f i x * f i x = weight T R x * (f i x) ^ 2 := by ring
        rw [hrew]
        calc weight T R x * (f i x) ^ 2
            ≤ weight T R x * ((Cf i) ^ 2 * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hfx (weight_pos T R x).le
          _ = (Cf i) ^ 2 * (weight T R x * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2) := by ring
      have htsum_le := Summable.tsum_le_tsum h1 (hprod_summ R hR i i)
        ((hCb R hR).1.mul_left ((Cf i) ^ 2))
      rw [tsum_mul_left] at htsum_le
      exact htsum_le.trans (mul_le_mul_of_nonneg_left (hCb R hR).2 (sq_nonneg _))
    calc (Gmat R).trace
        = ∑ i : Fin N, Gmat R i i := rfl
      _ ≤ ∑ i : Fin N, (Cf i) ^ 2 * (C_b * R ^ (d + 4)) := Finset.sum_le_sum fun i _ => hdiag i
      _ = C_tr * R ^ (d + 4) := by rw [← Finset.sum_mul]; simp only [C_tr]; ring
  have htr_nn : 0 ≤ (Gmat R).trace := by
    rw [(hG_posDef R hR).isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_nonneg fun i _ => ((hG_posDef R hR).eigenvalues_pos i).le
  calc (Gmat R).det
      ≤ ((Gmat R).trace) ^ N := posDef_det_le_trace_pow (hG_posDef R hR)
    _ ≤ (C_tr * R ^ (d + 4)) ^ N := pow_le_pow_left₀ htr_nn htr N
    _ = C_tr ^ N * (2 : ℝ) ^ (N * (d + 4) * k) := by
        simp only [R, mul_pow, ← pow_mul]
        congr 2; ring

set_option maxHeartbeats 600000 in
private lemma mass_conc_and_energy {G : Type} [Group G] [DecidableEq G]
    {T : Finset G} (hsym : ∀ t ∈ T, t⁻¹ ∈ T) (hgen : Subgroup.closure (T : Set G) = ⊤)
    {μ : G → ℝ} (hnn : ∀ x, 0 ≤ μ x) (hsum1 : HasSum μ 1) (hmu_sym : ∀ x, μ x⁻¹ = μ x)
    {ε : ℝ} (hε : 0 < ε)
    (hexp : Summable (fun s => μ s * Real.exp (ε * (wordLength T s : ℝ))))
    {c_T : ℝ} (hcT : 0 < c_T) (hT_pos : ∀ t ∈ T, c_T ≤ μ t)
    {K R_nat : ℕ} {A₁ : ℝ} (hK_exp : Real.exp (- (K : ℝ)) * A₁ ^ 2 ≤ 1 / 2)
    (hR_ge1 : 1 ≤ (R_nat : ℝ)) (hR_ge_eps : 4 / ε ≤ (R_nat : ℝ))
    (hw2 : Summable (fun x : G => weight T (R_nat : ℝ) x * ((wordLength T x + 1 : ℕ) : ℝ) ^ 2))
    {g : G → ℝ} (hg_harm : g ∈ harmonicFunctions T μ) (hg_ne : g ≠ 0)
    (hg_sq_R : Summable (fun x : G => weight T (R_nat : ℝ) x * (g x) ^ 2))
    (hg_sq_2R : Summable (fun x : G => weight T (2 * (R_nat : ℝ)) x * (g x) ^ 2))
    (hg_ratio : (∑' x : G, weight T (2 * (R_nat : ℝ)) x * (g x) ^ 2) ≤
      A₁ ^ 2 * (∑' x : G, weight T (R_nat : ℝ) x * (g x) ^ 2)) :
    let M_μ := ∑' s : G, μ s * (wordLength T s : ℝ) ^ 2 * Real.exp ((ε / 2) * (wordLength T s : ℝ))
    let C₂ := 64 * M_μ * Real.exp (4 * (K : ℝ)) / (3 * c_T)
    0 < ∑ x ∈ ball T (K * R_nat), (g x) ^ 2 ∧
    ∑ u ∈ ball T (2 * K * R_nat), ∑ t ∈ T, (g (u * t) - g u) ^ 2 ≤
      (C₂ / (R_nat : ℝ) ^ 2) * ∑ x ∈ ball T (K * R_nat), (g x) ^ 2 := by
  intro M_μ C₂
  let R : ℝ := (R_nat : ℝ)
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hg_norm_pos : 0 < ∑' x : G, weight T R x * (g x) ^ 2 := by
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hg_ne
    exact lt_of_lt_of_le (mul_pos (weight_pos T R x₀) (sq_pos_of_ne_zero hx₀))
      (hg_sq_R.le_tsum x₀ (fun x _ => mul_nonneg (weight_pos T R x).le (sq_nonneg _)))
  have hmass_conc : (1 / 2 : ℝ) * (∑' x : G, weight T R x * (g x) ^ 2) ≤
      ∑ x ∈ ball T (K * R_nat), (g x) ^ 2 := by
    let f_in : G → ℝ := fun x => if x ∈ ball T (K * R_nat) then weight T R x * (g x) ^ 2 else 0
    let f_out : G → ℝ := fun x => if x ∈ ball T (K * R_nat) then 0 else weight T R x * (g x) ^ 2
    have hfin_summ : Summable f_in := summable_of_ne_finset_zero (s := ball T (K * R_nat))
      (fun x hx => by simp [f_in, hx])
    have hfout_summ : Summable f_out := Summable.of_nonneg_of_le
      (fun x => by simp only [f_out]; split_ifs <;> [exact le_rfl; exact mul_nonneg (weight_pos T R x).le (sq_nonneg _)])
      (fun x => by simp only [f_out]; split_ifs <;> [exact mul_nonneg (weight_pos T R x).le (sq_nonneg _); exact le_rfl])
      hg_sq_R
    have hsplit : ∑' x : G, weight T R x * (g x) ^ 2 =
        (∑ x ∈ ball T (K * R_nat), weight T R x * (g x) ^ 2) + ∑' x : G, f_out x := by
      have hadd : (fun x : G => weight T R x * (g x) ^ 2) = fun x => f_in x + f_out x := by
        ext x; simp only [f_in, f_out]; split_ifs <;> ring
      have hfin_eq : ∑' x : G, f_in x = ∑ x ∈ ball T (K * R_nat), weight T R x * (g x) ^ 2 := by
        rw [tsum_eq_sum (s := ball T (K * R_nat)) (fun x hx => by simp [f_in, hx])]
        exact Finset.sum_congr rfl fun x hx => by simp [f_in, hx]
      conv_lhs => rw [hadd]
      rw [hfin_summ.tsum_add hfout_summ, hfin_eq]
    have htail : ∑' x : G, f_out x ≤
        Real.exp (- (K : ℝ)) * (∑' x : G, weight T (2 * R) x * (g x) ^ 2) := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun x => ?_) hfout_summ (hg_sq_2R.mul_left _)
      simp only [f_out]
      split_ifs with hx
      · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (weight_pos T (2 * R) x).le (sq_nonneg _))
      · have hx_gt : K * R_nat < wordLength T x := by
          have := mt (mem_ball_iff hsym hgen (K * R_nat) x).mpr hx
          omega
        have hKR : (K : ℝ) ≤ (wordLength T x : ℝ) / R := by
          rw [le_div_iff₀ hRpos]
          have : (K : ℝ) * (R_nat : ℝ) ≤ (wordLength T x : ℝ) := by exact_mod_cast hx_gt.le
          exact this
        have hw_le : weight T R x ≤ Real.exp (- (K : ℝ)) * weight T (2 * R) x := by
          rw [weight_eq_exp, weight_eq_exp, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hrew : - 2 * (wordLength T x : ℝ) / R =
              - ((wordLength T x : ℝ) / R) + (- 2 * (wordLength T x : ℝ) / (2 * R)) := by
            field_simp [hRpos.ne']; ring
          rw [hrew]; linarith
        calc weight T R x * (g x) ^ 2
            ≤ (Real.exp (- (K : ℝ)) * weight T (2 * R) x) * (g x) ^ 2 :=
              mul_le_mul_of_nonneg_right hw_le (sq_nonneg _)
          _ = Real.exp (- (K : ℝ)) * (weight T (2 * R) x * (g x) ^ 2) := by ring
    have htail_half : ∑' x : G, f_out x ≤
        (1 / 2 : ℝ) * (∑' x : G, weight T R x * (g x) ^ 2) := by
      calc ∑' x : G, f_out x
          ≤ Real.exp (- (K : ℝ)) * (∑' x : G, weight T (2 * R) x * (g x) ^ 2) := htail
        _ ≤ Real.exp (- (K : ℝ)) * (A₁ ^ 2 * (∑' x : G, weight T R x * (g x) ^ 2)) :=
            mul_le_mul_of_nonneg_left hg_ratio (Real.exp_pos _).le
        _ = (Real.exp (- (K : ℝ)) * A₁ ^ 2) * (∑' x : G, weight T R x * (g x) ^ 2) := by ring
        _ ≤ (1 / 2 : ℝ) * (∑' x : G, weight T R x * (g x) ^ 2) :=
            mul_le_mul_of_nonneg_right hK_exp hg_norm_pos.le
    have hball_le : ∑ x ∈ ball T (K * R_nat), weight T R x * (g x) ^ 2 ≤
        ∑ x ∈ ball T (K * R_nat), (g x) ^ 2 :=
      Finset.sum_le_sum fun x _ => by
        have h1 : weight T R x ≤ 1 := weight_le_one T hRpos x
        nlinarith [sq_nonneg (g x)]
    linarith
  refine ⟨by linarith, ?_⟩
  have hCacc := caccioppoli_global hsym hgen hnn hsum1 hmu_sym hε hexp hR_ge_eps hw2 hg_harm
  have hsubsum : ∑ u ∈ ball T (2 * K * R_nat), ∑ t ∈ T,
      μ t * weight T R u * (g (u * t) - g u) ^ 2 ≤
      ∑' p : G × G, μ p.2 * weight T R p.1 * (g (p.1 * p.2) - g p.1) ^ 2 := by
    rw [← Finset.sum_product']
    exact hCacc.1.sum_le_tsum (ball T (2 * K * R_nat) ×ˢ T)
      (fun p _ => mul_nonneg (mul_nonneg (hnn p.2) (weight_pos T R p.1).le) (sq_nonneg _))
  have hlow : c_T * Real.exp (- 4 * (K : ℝ)) *
      ∑ u ∈ ball T (2 * K * R_nat), ∑ t ∈ T, (g (u * t) - g u) ^ 2 ≤
      ∑ u ∈ ball T (2 * K * R_nat), ∑ t ∈ T, μ t * weight T R u * (g (u * t) - g u) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have hu_len : wordLength T u ≤ 2 * K * R_nat := (mem_ball_iff hsym hgen _ u).mp hu
    have hw_low : Real.exp (- 4 * (K : ℝ)) ≤ weight T R u := by
      rw [weight_eq_exp]
      apply Real.exp_le_exp.mpr
      have hu_r : (wordLength T u : ℝ) ≤ 2 * (K : ℝ) * R := by
        have : (wordLength T u : ℝ) ≤ ((2 * K * R_nat : ℕ) : ℝ) := by exact_mod_cast hu_len
        simpa [R] using this
      rw [le_div_iff₀ hRpos]
      linarith
    have hprod_le : c_T * Real.exp (- 4 * (K : ℝ)) ≤ μ t * weight T R u :=
      mul_le_mul (hT_pos t ht) hw_low (Real.exp_pos _).le (hnn t)
    exact mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)
  have hMμ_nn : 0 ≤ M_μ :=
    tsum_nonneg fun s => mul_nonneg (mul_nonneg (hnn s) (sq_nonneg _)) (Real.exp_pos _).le
  have h1 : c_T * Real.exp (- 4 * (K : ℝ)) *
      ∑ u ∈ ball T (2 * K * R_nat), ∑ t ∈ T, (g (u * t) - g u) ^ 2 ≤
      (32 / 3 * M_μ / R ^ 2) * (∑' x : G, weight T R x * (g x) ^ 2) :=
    hlow.trans (hsubsum.trans hCacc.2)
  have h2 : (32 / 3 * M_μ / R ^ 2) * (∑' x : G, weight T R x * (g x) ^ 2) ≤
      (64 / 3 * M_μ / R ^ 2) * ∑ x ∈ ball T (K * R_nat), (g x) ^ 2 := by
    have hnn_coef : 0 ≤ 32 / 3 * M_μ / R ^ 2 := by positivity
    have hcoef_eq : 64 / 3 * M_μ / R ^ 2 = (32 / 3 * M_μ / R ^ 2) * 2 := by ring
    rw [hcoef_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [hmass_conc]) hnn_coef
  have h3 := h1.trans h2
  have hfac_pos : 0 < c_T * Real.exp (- 4 * (K : ℝ)) := by positivity
  have h4 := (le_div_iff₀' hfac_pos).mpr h3
  have hrhs_eq : (64 / 3 * M_μ / R ^ 2) * (∑ x ∈ ball T (K * R_nat), (g x) ^ 2) /
      (c_T * Real.exp (- 4 * (K : ℝ))) =
      (C₂ / R ^ 2) * ∑ x ∈ ball T (K * R_nat), (g x) ^ 2 := by
    have hexp_inv : (Real.exp (- 4 * (K : ℝ)))⁻¹ = Real.exp (4 * (K : ℝ)) := by
      rw [← Real.exp_neg]; congr 1; ring
    simp only [C₂]
    rw [div_eq_mul_inv, mul_inv, hexp_inv]
    field_simp [hcT.ne', hRpos.ne']
  exact hrhs_eq ▸ h4

set_option maxHeartbeats 800000 in
private lemma kleiner_main_with_pos_gen {G : Type} [Group G] [DecidableEq G]
    (T : Finset G) (hsym : ∀ t ∈ T, t⁻¹ ∈ T) (hgen : Subgroup.closure (T : Set G) = ⊤)
    (μ : G → ℝ) (hnn : ∀ x, 0 ≤ μ x) (hsum1 : HasSum μ 1) (hmu_sym : ∀ x, μ x⁻¹ = μ x)
    {ε : ℝ} (hε : 0 < ε)
    (hexp : Summable (fun s => μ s * Real.exp (ε * (wordLength T s : ℝ))))
    {c_T : ℝ} (hcT : 0 < c_T) (hT_pos : ∀ t ∈ T, c_T ≤ μ t)
    {C_vol : ℝ} {d : ℕ} (hC_vol : 1 ≤ C_vol) (hd : 1 ≤ d)
    (hvol : ∀ n : ℕ, ((ball T n).card : ℝ) ≤ C_vol * ((n + 1 : ℕ) : ℝ) ^ d) :
    FiniteDimensional ℝ (Submodule.span ℝ (harmonicFunctions T μ)) := by
  obtain ⟨H_sub, hH_eq⟩ := harmonicFunctions_submodule T μ
  have hspan_eq : Submodule.span ℝ (harmonicFunctions T μ) = H_sub := by
    rw [← hH_eq, Submodule.span_eq]
  rw [hspan_eq]
  let A₁ : ℝ := (2 : ℝ) ^ (7 * (d + 4))
  have hA₁_gt : 1 < A₁ := one_lt_pow₀ (by norm_num) (by omega)
  let K : ℕ := 14 * (d + 4) + 1
  have hK_exp : Real.exp (- (K : ℝ)) * A₁ ^ 2 ≤ 1 / 2 := by
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hA1_sq : A₁ ^ 2 ≤ Real.exp ((14 * (d + 4) : ℕ) : ℝ) := by
      have heq : A₁ ^ 2 = (2 : ℝ) ^ (14 * (d + 4)) := by
        simp only [A₁, ← pow_mul]; congr 1; ring
      rw [heq, show ((14 * (d + 4) : ℕ) : ℝ) = ((14 * (d + 4) : ℕ) : ℝ) * 1 by ring,
        Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h2_le_e _
    have hK_split : Real.exp (- (K : ℝ)) =
        Real.exp (-1) * Real.exp (- ((14 * (d + 4) : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; simp only [K]; push_cast; ring
    rw [hK_split]
    have hcancel : Real.exp (- ((14 * (d + 4) : ℕ) : ℝ)) * Real.exp ((14 * (d + 4) : ℕ) : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have heinv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h2_le_e
    calc Real.exp (-1) * Real.exp (- ((14 * (d + 4) : ℕ) : ℝ)) * A₁ ^ 2
        ≤ Real.exp (-1) * (Real.exp (- ((14 * (d + 4) : ℕ) : ℝ)) *
            Real.exp ((14 * (d + 4) : ℕ) : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hA1_sq (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [hcancel, mul_one]
      _ ≤ 1 / 2 := heinv
  let M_μ : ℝ := ∑' s : G, μ s * (wordLength T s : ℝ) ^ 2 * Real.exp ((ε / 2) * (wordLength T s : ℝ))
  have hMμ_nn : 0 ≤ M_μ :=
    tsum_nonneg fun s => mul_nonneg (mul_nonneg (hnn s) (sq_nonneg _)) (Real.exp_pos _).le
  let C₂ : ℝ := 64 * M_μ * Real.exp (4 * (K : ℝ)) / (3 * c_T)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  let B₁ : ℝ := (2 : ℝ) ^ (21 * d)
  have hB₁_pos : 0 < B₁ := by positivity
  obtain ⟨q₀, hq₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * B₁ ^ 2 * C₂ + 1) by positivity)
    (show (1 / 4 : ℝ) < 1 by norm_num)
  let q : ℕ := q₀ + 1
  have hq_contr : (2 / (4 : ℝ) ^ q) * B₁ ^ 2 * C₂ < 1 := by
    have hpow_le : (1 / 4 : ℝ) ^ q ≤ (1 / 4 : ℝ) ^ q₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ q₀)
    have hlt : (1 / 4 : ℝ) ^ q < 1 / (2 * B₁ ^ 2 * C₂ + 1) := lt_of_le_of_lt hpow_le hq₀
    have hden : 0 < 2 * B₁ ^ 2 * C₂ + 1 := by positivity
    have h1 := (lt_div_iff₀ hden).mp hlt
    have h2 : (2 / (4 : ℝ) ^ q) * B₁ ^ 2 * C₂ = (1 / 4 : ℝ) ^ q * (2 * B₁ ^ 2 * C₂) := by
      rw [one_div, inv_pow]; ring
    rw [h2]
    have h3 : 0 < (1 / 4 : ℝ) ^ q := by positivity
    nlinarith
  let p₂ : ℕ := K + q + 2
  let M₀ : ℕ := 2 ^ (7 * p₂ * d)
  refine finiteDimensional_of_linIndep_bound (N₀ := 2 * M₀) ?_
  intro v hv_li
  let N : ℕ := 2 * M₀ + 1
  have hN_pos : 1 ≤ N := by omega
  let f : Fin N → G → ℝ := fun i => (v i).1
  have hf_harm : ∀ i : Fin N, f i ∈ harmonicFunctions T μ := fun i => by
    have := (v i).2
    rwa [← SetLike.mem_coe, hH_eq] at this
  have hf_li : LinearIndependent ℝ f := hv_li.map' H_sub.subtype (Submodule.ker_subtype H_sub)
  let fc : (Fin N → ℝ) → (G → ℝ) := fun c x => ∑ i : Fin N, c i * f i x
  have hfc_harm : ∀ c : Fin N → ℝ, fc c ∈ harmonicFunctions T μ := fun c => by
    have heq : (∑ i : Fin N, c i • v i : H_sub).1 = fc c := by
      ext x; simp [fc, f, Finset.sum_apply]
    have hmem' : (∑ i : Fin N, c i • v i : H_sub).1 ∈ harmonicFunctions T μ := by
      rw [← hH_eq]; exact (∑ i : Fin N, c i • v i : H_sub).2
    rwa [heq] at hmem'
  have hfc_ne_zero : ∀ c : Fin N → ℝ, c ≠ 0 → fc c ≠ 0 := fun c hc h0 => by
    have hsum0 : ∑ i : Fin N, c i • f i = 0 := by
      ext x; simpa [fc] using congrFun h0 x
    have hzero := (linearIndependent_iff'.mp hf_li) Finset.univ c hsum0
    apply hc; ext i; exact hzero i (mem_univ i)
  obtain ⟨C_b, hCb_pos, hCb⟩ := summable_weight_poly hsym hgen (by linarith : 0 < C_vol) hvol 2
  obtain ⟨Gmat, C_tr, hCtr_pos, hG_posDef, hG_quad, hG_le, hD_growth⟩ :=
    gram_matrix_properties hN_pos hCb_pos hCb hf_harm hf_li
  let D_seq : ℕ → ℝ := fun k => (Gmat ((2 : ℝ) ^ k)).det
  have h2_ge_one : ∀ k : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ k := fun k => one_le_pow₀ (by norm_num)
  have hD_pos : ∀ k : ℕ, 0 < D_seq k := fun k => (hG_posDef _ (h2_ge_one k)).det_pos
  have hD_mono : Monotone D_seq := fun a b hab =>
    (posDef_det_mono_and_half_subspace (hG_posDef _ (h2_ge_one a)) (hG_posDef _ (h2_ge_one b))
      (hG_le (h2_ge_one a) (pow_le_pow_right₀ (by norm_num) hab))).1
  let V_seq : ℕ → ℝ := fun k => ((ball T (2 ^ k)).card : ℝ)
  have hV_pos : ∀ k : ℕ, 0 < V_seq k := fun k => by
    dsimp only [V_seq]; exact_mod_cast ball_card_pos hsym hgen (2 ^ k)
  have hV_mono : Monotone V_seq := fun a b hab => by
    dsimp only [V_seq]
    exact_mod_cast Finset.card_le_card (ball_mono T (Nat.pow_le_pow_right (by norm_num : 0 < 2) hab))
  have hV_growth : ∀ k : ℕ, V_seq k ≤ (C_vol * (2 : ℝ) ^ d) * (2 : ℝ) ^ (d * k) := fun k => by
    have h1 := hvol (2 ^ k)
    have h2 : ((2 ^ k + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := h2_ge_one k
      push_cast; linarith
    calc V_seq k
        ≤ C_vol * ((2 ^ k + 1 : ℕ) : ℝ) ^ d := h1
      _ ≤ C_vol * (2 * (2 : ℝ) ^ k) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 d) (by linarith)
      _ = (C_vol * (2 : ℝ) ^ d) * (2 : ℝ) ^ (d * k) := by rw [mul_pow, ← pow_mul]; ring
  obtain ⟨m_eps, hm_eps⟩ := exists_nat_gt (4 / ε)
  let m₀ : ℕ := max (q + 1) m_eps
  have hm₀_q : q + 1 ≤ m₀ := le_max_left _ _
  have hm₀_eps : 4 / ε ≤ (2 : ℝ) ^ m₀ := by
    have h1 : (m_eps : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast le_max_right (q + 1) m_eps
    have h2 : (m₀ : ℝ) ≤ (2 : ℝ) ^ m₀ := by exact_mod_cast (Nat.lt_two_pow_self (n := m₀)).le
    exact hm_eps.le.trans (h1.trans h2)
  obtain ⟨L₁, hL₁⟩ := bad_scale_card_bound hD_pos hD_mono (pow_pos hCtr_pos N)
    (by nlinarith : 1 ≤ N * (d + 4)) hD_growth m₀ 1 (le_refl 1)
  obtain ⟨L₂, hL₂⟩ := bad_scale_card_bound hV_pos hV_mono (by positivity : 0 < C_vol * (2 : ℝ) ^ d)
    hd hV_growth (m₀ - (q + 1)) 3 (by norm_num)
  obtain ⟨L₃, hL₃⟩ := bad_scale_card_bound hV_pos hV_mono (by positivity : 0 < C_vol * (2 : ℝ) ^ d)
    hd hV_growth (m₀ - (q + 1)) p₂ (by omega)
  let L : ℕ := max (max L₁ (max L₂ L₃)) 1
  have hL_pos : 1 ≤ L := le_max_right _ _
  let Bad1 := (Finset.Ico m₀ (m₀ + L)).filter
    (fun m => (2 : ℝ) ^ (7 * 1 * (N * (d + 4))) * D_seq m < D_seq (m + 1))
  let Bad2 := (Finset.Ico m₀ (m₀ + L)).filter
    (fun m => (2 : ℝ) ^ (7 * 3 * d) * V_seq (m - (q + 1)) < V_seq (m - (q + 1) + 3))
  let Bad3 := (Finset.Ico m₀ (m₀ + L)).filter
    (fun m => (2 : ℝ) ^ (7 * p₂ * d) * V_seq (m - (q + 1)) < V_seq (m - (q + 1) + p₂))
  have hBad1_le : 7 * Bad1.card ≤ 2 * L :=
    hL₁ L (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBad2_le : 7 * Bad2.card ≤ 2 * L := by
    have hcard : Bad2.card = ((Finset.Ico (m₀ - (q + 1)) (m₀ - (q + 1) + L)).filter
        (fun k => (2 : ℝ) ^ (7 * 3 * d) * V_seq k < V_seq (k + 3))).card := by
      refine Finset.card_bij (fun m _ => m - (q + 1)) ?_ ?_ ?_
      · intro m hm
        simp only [Bad2, Finset.mem_filter, Finset.mem_Ico] at hm ⊢; exact ⟨by omega, hm.2⟩
      · intro a ha b hb hab
        simp only [Bad2, Finset.mem_filter, Finset.mem_Ico] at ha hb; omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ico] at hk
        refine ⟨k + (q + 1), ?_, by omega⟩
        simp only [Bad2, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨by omega, by simpa [Nat.add_sub_cancel] using hk.2⟩
    rw [hcard]
    exact hL₂ L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
  have hBad3_le : 7 * Bad3.card ≤ 2 * L := by
    have hcard : Bad3.card = ((Finset.Ico (m₀ - (q + 1)) (m₀ - (q + 1) + L)).filter
        (fun k => (2 : ℝ) ^ (7 * p₂ * d) * V_seq k < V_seq (k + p₂))).card := by
      refine Finset.card_bij (fun m _ => m - (q + 1)) ?_ ?_ ?_
      · intro m hm
        simp only [Bad3, Finset.mem_filter, Finset.mem_Ico] at hm ⊢; exact ⟨by omega, hm.2⟩
      · intro a ha b hb hab
        simp only [Bad3, Finset.mem_filter, Finset.mem_Ico] at ha hb; omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ico] at hk
        refine ⟨k + (q + 1), ?_, by omega⟩
        simp only [Bad3, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨by omega, by simpa [Nat.add_sub_cancel] using hk.2⟩
    rw [hcard]
    exact hL₃ L (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
  have hunion_lt : (Bad1 ∪ (Bad2 ∪ Bad3)).card < (Finset.Ico m₀ (m₀ + L)).card := by
    have h1 := Finset.card_union_le Bad1 (Bad2 ∪ Bad3)
    have h2 := Finset.card_union_le Bad2 Bad3
    have h3 : (Finset.Ico m₀ (m₀ + L)).card = L := by simp
    omega
  have hgood_exists : ∃ m ∈ Finset.Ico m₀ (m₀ + L), m ∉ Bad1 ∪ (Bad2 ∪ Bad3) := by
    by_contra hall
    push Not at hall
    exact (not_le_of_gt hunion_lt) (Finset.card_le_card fun m hm => hall m hm)
  obtain ⟨m, hm_Ico, hm_good⟩ := hgood_exists
  have hm_ge : m₀ ≤ m := (Finset.mem_Ico.mp hm_Ico).1
  have hm_q : q + 1 ≤ m := le_trans hm₀_q hm_ge
  have hm_not1 : D_seq (m + 1) ≤ (2 : ℝ) ^ (7 * 1 * (N * (d + 4))) * D_seq m := by
    by_contra hlt; push Not at hlt
    exact hm_good (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm_Ico, hlt⟩))
  have hm_not2 : V_seq (m - (q + 1) + 3) ≤ (2 : ℝ) ^ (7 * 3 * d) * V_seq (m - (q + 1)) := by
    by_contra hlt; push Not at hlt
    exact hm_good (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm_Ico, hlt⟩)))
  have hm_not3 : V_seq (m - (q + 1) + p₂) ≤ (2 : ℝ) ^ (7 * p₂ * d) * V_seq (m - (q + 1)) := by
    by_contra hlt; push Not at hlt
    exact hm_good (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm_Ico, hlt⟩)))
  let R_nat : ℕ := 2 ^ m
  let R : ℝ := (R_nat : ℝ)
  let s : ℕ := 2 ^ (m - (q + 1))
  have hR_eq : R = (2 : ℝ) ^ m := by simp [R, R_nat]
  have h2R_eq : 2 * R = (2 : ℝ) ^ (m + 1) := by rw [hR_eq, pow_succ']
  have hR_ge1 : 1 ≤ R := hR_eq ▸ h2_ge_one m
  have h2R_ge1 : 1 ≤ 2 * R := by linarith
  have hR_ge_eps : 4 / ε ≤ R :=
    hm₀_eps.trans (hR_eq ▸ pow_le_pow_right₀ (by norm_num) hm_ge)
  have hD_ratio : (Gmat (2 * R)).det ≤ A₁ ^ N * (Gmat R).det := by
    rw [h2R_eq, hR_eq]
    have hpow_eq : A₁ ^ N = (2 : ℝ) ^ (7 * 1 * (N * (d + 4))) := by
      simp only [A₁, ← pow_mul]; congr 1; ring
    rw [hpow_eq]; exact hm_not1
  obtain ⟨W, hW_dim, hW_bound⟩ :=
    (posDef_det_mono_and_half_subspace (hG_posDef R hR_ge1) (hG_posDef (2 * R) h2R_ge1)
      (hG_le hR_ge1 (by linarith))).2 A₁ hA₁_gt hD_ratio
  obtain ⟨P, hP_sub, hP_sep, hP_cov⟩ := exists_separated_net hsym hgen (K * R_nat) s
  have hP_card_le : P.card ≤ M₀ := by
    have hrad_le : K * R_nat + s ≤ 2 ^ (m - (q + 1) + p₂) := by
      have hs_le : s ≤ R_nat := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hK1 : K + 1 ≤ 2 ^ (K + 1) := (Nat.lt_two_pow_self (n := K + 1)).le
      have hexp_eq : m - (q + 1) + p₂ = m + (K + 1) := by simp only [p₂]; omega
      rw [hexp_eq, pow_add]
      calc K * R_nat + s ≤ K * R_nat + R_nat := Nat.add_le_add_left hs_le _
        _ = R_nat * (K + 1) := by ring
        _ ≤ R_nat * 2 ^ (K + 1) := Nat.mul_le_mul_left _ hK1
    have h1 : (P.card : ℝ) * V_seq (m - (q + 1)) ≤ V_seq (m - (q + 1) + p₂) := by
      have hnat : P.card * (ball T s).card ≤ (ball T (2 ^ (m - (q + 1) + p₂))).card :=
        (net_card_mul_le hsym hgen hP_sub hP_sep).trans
          (Finset.card_le_card (ball_mono T hrad_le))
      dsimp only [V_seq]
      exact_mod_cast hnat
    have h2 : (P.card : ℝ) * V_seq (m - (q + 1)) ≤ (M₀ : ℝ) * V_seq (m - (q + 1)) := by
      have hM0 : (M₀ : ℝ) = (2 : ℝ) ^ (7 * p₂ * d) := by simp [M₀]
      rw [hM0]; exact h1.trans hm_not3
    exact_mod_cast le_of_mul_le_mul_right h2 (hV_pos (m - (q + 1)))
  let Φ : W →ₗ[ℝ] (P → ℝ) :=
    { toFun := fun c x => ∑ y ∈ ball T (2 * s), fc c.1 (x.1 * y)
      map_add' := fun c₁ c₂ => by
        ext x
        simp only [Pi.add_apply, Submodule.coe_add, fc, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by simp only [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext x
        simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply, fc,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by simp only [mul_assoc] }
  have hdim_lt : Module.finrank ℝ (P → ℝ) < Module.finrank ℝ W := by
    rw [Module.finrank_pi, Fintype.card_coe]; omega
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := fun hbot => by
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    omega
  obtain ⟨⟨c, hcW⟩, hc_ker, hc_ne_sub⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hc_ne : c ≠ 0 := fun h => hc_ne_sub (Subtype.ext h)
  have havg_zero : ∀ x ∈ P, ∑ y ∈ ball T (2 * s), fc c (x * y) = 0 := fun x hx => by
    simpa [Φ] using congrFun (LinearMap.mem_ker.mp hc_ker) ⟨x, hx⟩
  let g : G → ℝ := fc c
  have hg_ratio : (∑' x : G, weight T (2 * R) x * (g x) ^ 2) ≤
      A₁ ^ 2 * (∑' x : G, weight T R x * (g x) ^ 2) := by
    rw [← (hG_quad (2 * R) h2R_ge1 c).2, ← (hG_quad R hR_ge1 c).2]
    exact hW_bound c hcW
  obtain ⟨hball_pos, hEnergy_bound⟩ :=
    mass_conc_and_energy hsym hgen hnn hsum1 hmu_sym hε hexp hcT hT_pos hK_exp
      hR_ge1 hR_ge_eps (hCb R hR_ge1).1 (hfc_harm c) (hfc_ne_zero c hc_ne)
      (hG_quad R hR_ge1 c).1 (hG_quad (2 * R) h2R_ge1 c).1 hg_ratio
  have hB1_ratio1 : (((ball T (2 * (2 * s))).card : ℝ) / ((ball T (2 * s)).card : ℝ)) ≤ B₁ := by
    have h8s : 8 * s = 2 ^ (m - (q + 1) + 3) := by simp only [s, pow_add]; ring
    have hnum : (ball T (2 * (2 * s))).card ≤ (ball T (8 * s)).card :=
      Finset.card_le_card (ball_mono T (by omega))
    have hden : (ball T s).card ≤ (ball T (2 * s)).card :=
      Finset.card_le_card (ball_mono T (by omega))
    have hpos_s : (0 : ℝ) < ((ball T s).card : ℝ) := by exact_mod_cast ball_card_pos hsym hgen s
    calc ((ball T (2 * (2 * s))).card : ℝ) / ((ball T (2 * s)).card : ℝ)
        ≤ ((ball T (8 * s)).card : ℝ) / ((ball T s).card : ℝ) :=
          div_le_div₀ (by positivity) (by exact_mod_cast hnum) hpos_s (by exact_mod_cast hden)
      _ = V_seq (m - (q + 1) + 3) / V_seq (m - (q + 1)) := by simp [V_seq, h8s, s]
      _ ≤ B₁ := by
          rw [div_le_iff₀ (hV_pos (m - (q + 1)))]
          simpa [B₁, show 7 * 3 * d = 21 * d by ring] using hm_not2
  have hB1_overlap : ∀ u : G,
      ((P.filter (fun x => wordLength T (x⁻¹ * u) ≤ 6 * s)).card : ℝ) ≤ B₁ := fun u => by
    have h8s : 8 * s = 2 ^ (m - (q + 1) + 3) := by simp only [s, pow_add]; ring
    have h1 : ((P.filter (fun x => wordLength T (x⁻¹ * u) ≤ 6 * s)).card : ℝ) *
        V_seq (m - (q + 1)) ≤ V_seq (m - (q + 1) + 3) := by
      have hnat := net_overlap_card_le hsym hgen hP_sep u
      simpa [V_seq, h8s, s] using (by exact_mod_cast hnat :
        ((P.filter (fun x => wordLength T (x⁻¹ * u) ≤ 6 * s)).card : ℝ) *
          ((ball T s).card : ℝ) ≤ ((ball T (8 * s)).card : ℝ))
    have h2 : V_seq (m - (q + 1) + 3) ≤ B₁ * V_seq (m - (q + 1)) := by
      simpa [B₁, show 7 * 3 * d = 21 * d by ring] using hm_not2
    exact le_of_mul_le_mul_right (h1.trans h2) (hV_pos (m - (q + 1)))
  let E_u : G → ℝ := fun u => ∑ t ∈ T, (g (u * t) - g u) ^ 2
  have hEu_nn : ∀ u : G, 0 ≤ E_u u := fun u => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcov_le : ∑ z ∈ ball T (K * R_nat), (g z) ^ 2 ≤
      ∑ x ∈ P, ∑ y ∈ ball T (2 * s), (g (x * y)) ^ 2 := by
    have hsub : ball T (K * R_nat) ⊆ P.biUnion (fun x => (ball T (2 * s)).image (fun y => x * y)) := by
      intro z hz
      obtain ⟨x, hxP, hxz⟩ := hP_cov z hz
      refine Finset.mem_biUnion.mpr ⟨x, hxP, Finset.mem_image.mpr ⟨x⁻¹ * z, ?_, by group⟩⟩
      exact (mem_ball_iff hsym hgen (2 * s) _).mpr hxz
    calc ∑ z ∈ ball T (K * R_nat), (g z) ^ 2
        ≤ ∑ z ∈ P.biUnion (fun x => (ball T (2 * s)).image (fun y => x * y)), (g z) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ x ∈ P, ∑ z ∈ (ball T (2 * s)).image (fun y => x * y), (g z) ^ 2 :=
          finset_sum_biUnion_le P (fun x => (ball T (2 * s)).image (fun y => x * y))
            (fun z => (g z) ^ 2) (fun _ => sq_nonneg _)
      _ = ∑ x ∈ P, ∑ y ∈ ball T (2 * s), (g (x * y)) ^ 2 :=
          Finset.sum_congr rfl fun x _ =>
            Finset.sum_image (fun _ _ _ _ hab => mul_left_cancel hab)
  have hpoinc_sum : ∑ x ∈ P, ∑ y ∈ ball T (2 * s), (g (x * y)) ^ 2 ≤
      2 * ((2 * s : ℕ) : ℝ) ^ 2 * B₁ *
        ∑ x ∈ P, ∑ u ∈ (ball T (6 * s)).image (fun w => x * w), E_u u := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hp := discrete_poincare hsym hgen (2 * s) (fun y => g (x * y))
    rw [havg_zero x hx, zero_div] at hp
    simp only [sub_zero] at hp
    have h6s : 3 * (2 * s) = 6 * s := by ring
    have hE_eq : ∑ u ∈ ball T (3 * (2 * s)), ∑ t ∈ T, (g (x * (u * t)) - g (x * u)) ^ 2 =
        ∑ v ∈ (ball T (6 * s)).image (fun w => x * w), E_u v := by
      rw [h6s, Finset.sum_image (fun _ _ _ _ hab => mul_left_cancel hab)]
      refine Finset.sum_congr rfl fun u _ => by simp only [E_u, mul_assoc]
    rw [hE_eq] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB1_ratio1 (by positivity))
      (Finset.sum_nonneg fun v _ => hEu_nn v))
  have hoverlap_sum : ∑ x ∈ P, ∑ u ∈ (ball T (6 * s)).image (fun w => x * w), E_u u ≤
      B₁ * ∑ u ∈ ball T (2 * K * R_nat), E_u u := by
    have hsub_u : ∀ x ∈ P, (ball T (6 * s)).image (fun w => x * w) ⊆ ball T (2 * K * R_nat) := by
      intro x hx u hu
      rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      rw [mem_ball_iff hsym hgen] at hw ⊢
      have hx_len : wordLength T x ≤ K * R_nat := (mem_ball_iff hsym hgen _ x).mp (hP_sub hx)
      have hs_le : s ≤ R_nat := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hK_ge6 : 6 ≤ K := by simp only [K]; omega
      calc wordLength T (x * w)
          ≤ wordLength T x + wordLength T w := wordLength_mul_le hsym hgen x w
        _ ≤ K * R_nat + 6 * s := Nat.add_le_add hx_len hw
        _ ≤ K * R_nat + 6 * R_nat := by omega
        _ ≤ K * R_nat + K * R_nat := Nat.add_le_add_left (Nat.mul_le_mul_right R_nat hK_ge6) _
        _ = 2 * K * R_nat := by ring
    have hrew : ∑ x ∈ P, ∑ u ∈ (ball T (6 * s)).image (fun w => x * w), E_u u =
        ∑ u ∈ ball T (2 * K * R_nat),
          ((P.filter (fun x => u ∈ (ball T (6 * s)).image (fun w => x * w))).card : ℝ) * E_u u := by
      have h1 : ∀ x ∈ P, ∑ u ∈ (ball T (6 * s)).image (fun w => x * w), E_u u =
          ∑ u ∈ ball T (2 * K * R_nat),
            if u ∈ (ball T (6 * s)).image (fun w => x * w) then E_u u else 0 := fun x hx => by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub_u x hx)]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hrew, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have hfilt_eq : P.filter (fun x => u ∈ (ball T (6 * s)).image (fun w => x * w)) =
        P.filter (fun x => wordLength T (x⁻¹ * u) ≤ 6 * s) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hx, w, hw, rfl⟩; exact ⟨hx, by simpa [mem_ball_iff hsym hgen] using hw⟩
      · rintro ⟨hx, hle⟩; exact ⟨hx, x⁻¹ * u, (mem_ball_iff hsym hgen _ _).mpr hle, by group⟩
    rw [hfilt_eq]
    exact mul_le_mul_of_nonneg_right (hB1_overlap u) (hEu_nn u)
  have h2s_div_R : ((2 * s : ℕ) : ℝ) ^ 2 / R ^ 2 = 1 / (4 : ℝ) ^ q := by
    have h2s_eq : (2 * s : ℕ) = 2 ^ (m - q) := by
      have : m - (q + 1) + 1 = m - q := by omega
      simp only [s, ← pow_succ', this]
    have hR_pow : R_nat = 2 ^ q * 2 ^ (m - q) := by
      simp only [R_nat, ← pow_add]; congr 1; omega
    have h2s_r : ((2 * s : ℕ) : ℝ) = (2 : ℝ) ^ (m - q) := by rw [h2s_eq]; push_cast; rfl
    have hR_r : R = (2 : ℝ) ^ q * (2 : ℝ) ^ (m - q) := by
      simp only [R, hR_pow]; push_cast; rfl
    rw [h2s_r, hR_r, mul_pow]
    have hne1 : ((2 : ℝ) ^ (m - q)) ^ 2 ≠ 0 := by positivity
    have h4q : ((2 : ℝ) ^ q) ^ 2 = (4 : ℝ) ^ q := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4q]
    field_simp [hne1]
  have hfinal : ∑ z ∈ ball T (K * R_nat), (g z) ^ 2 ≤
      ((2 / (4 : ℝ) ^ q) * B₁ ^ 2 * C₂) * ∑ z ∈ ball T (K * R_nat), (g z) ^ 2 := by
    calc ∑ z ∈ ball T (K * R_nat), (g z) ^ 2
        ≤ ∑ x ∈ P, ∑ y ∈ ball T (2 * s), (g (x * y)) ^ 2 := hcov_le
      _ ≤ 2 * ((2 * s : ℕ) : ℝ) ^ 2 * B₁ *
            ∑ x ∈ P, ∑ u ∈ (ball T (6 * s)).image (fun w => x * w), E_u u := hpoinc_sum
      _ ≤ 2 * ((2 * s : ℕ) : ℝ) ^ 2 * B₁ * (B₁ * ∑ u ∈ ball T (2 * K * R_nat), E_u u) :=
          mul_le_mul_of_nonneg_left hoverlap_sum (by positivity)
      _ ≤ 2 * ((2 * s : ℕ) : ℝ) ^ 2 * B₁ *
            (B₁ * ((C₂ / R ^ 2) * ∑ x ∈ ball T (K * R_nat), (g x) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEnergy_bound hB₁_pos.le)
            (by positivity)
      _ = (2 * (((2 * s : ℕ) : ℝ) ^ 2 / R ^ 2) * B₁ ^ 2 * C₂) *
            ∑ x ∈ ball T (K * R_nat), (g x) ^ 2 := by ring
      _ = ((2 / (4 : ℝ) ^ q) * B₁ ^ 2 * C₂) * ∑ x ∈ ball T (K * R_nat), (g x) ^ 2 := by
          rw [h2s_div_R]; ring
  nlinarith [hq_contr, hball_pos]

end KleinerR2H1

/-! ### Part 9: Final Assembly for `OMA.R_arxiv_1906_04971_R2.H1` -/

theorem OMA.solution : OMA.R_arxiv_1906_04971_R2.H1 := by
  classical
  intro G _ S hsymS hgenS μ hadm hpoly
  by_cases hfin : Finite G
  · have : Fintype G := Fintype.ofFinite G
    exact Submodule.finiteDimensional_of_le (le_top :
      Submodule.span ℝ (OMA.S_arxiv_1906_04971.harmonicFunctions S μ) ≤ ⊤)
  obtain ⟨T, hT_pos_strict, hsymT, hgenT⟩ :=
    KleinerR2H1.exists_finset_supp_gen S hgenS μ hadm
  have hT_ne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    have hbot : (⊥ : Subgroup G) = ⊤ := by simpa using hgenT
    have : Subsingleton G := ⟨fun a b => by
      have ha : a ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_top a
      have hb : b ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_top b
      simp only [Subgroup.mem_bot] at ha hb
      rw [ha, hb]⟩
    exact hfin Finite.of_subsingleton
  let c_T : ℝ := T.inf' hT_ne μ
  have hcT_pos : 0 < c_T := (Finset.lt_inf'_iff hT_ne).mpr hT_pos_strict
  have hT_pos : ∀ t ∈ T, c_T ≤ μ t := fun t ht => Finset.inf'_le μ ht
  obtain ⟨L₁, hL₁, hlip1⟩ := KleinerR2H1.wordLength_bilip hsymS hgenS hsymT hgenT
  obtain ⟨L₂, hL₂, hlip2⟩ := KleinerR2H1.wordLength_bilip hsymT hgenT hsymS hgenS
  obtain ⟨ε, hε, hexpS⟩ := hadm.2.2.2.2
  let ε' : ℝ := ε / (L₁ : ℝ)
  have hε' : 0 < ε' := div_pos hε (by exact_mod_cast hL₁)
  have hexpT : Summable (fun s => μ s * Real.exp (ε' * (OMA.S_arxiv_1906_04971.wordLength T s : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun s => mul_nonneg (hadm.1 s) (Real.exp_pos _).le)
      (fun s => ?_) hexpS
    apply mul_le_mul_of_nonneg_left _ (hadm.1 s)
    apply Real.exp_le_exp.mpr
    have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast hL₁
    have h1 : (OMA.S_arxiv_1906_04971.wordLength T s : ℝ) ≤
        (L₁ : ℝ) * (OMA.S_arxiv_1906_04971.wordLength S s : ℝ) := by exact_mod_cast hlip1 s
    have h2 : ε' * (OMA.S_arxiv_1906_04971.wordLength T s : ℝ) ≤
        ε' * ((L₁ : ℝ) * (OMA.S_arxiv_1906_04971.wordLength S s : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hε'.le
    have h3 : ε' * ((L₁ : ℝ) * (OMA.S_arxiv_1906_04971.wordLength S s : ℝ)) =
        ε * (OMA.S_arxiv_1906_04971.wordLength S s : ℝ) := by
      simp only [ε']; field_simp [hL1_pos.ne']
    exact h3 ▸ h2
  obtain ⟨C_p, d_p, hCp_pos, hCp⟩ := hpoly
  let d : ℕ := d_p + 1
  let C_vol : ℝ := max 1 (C_p * (L₂ : ℝ) ^ d_p)
  have hCvol_ge1 : 1 ≤ C_vol := le_max_left _ _
  have hvolT : ∀ n : ℕ, ((KleinerR2H1.ball T n).card : ℝ) ≤ C_vol * ((n + 1 : ℕ) : ℝ) ^ d := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [KleinerR2H1.ball, Finset.card_singleton, Nat.cast_one, Nat.zero_add, one_pow, mul_one]
      exact hCvol_ge1
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hsub : KleinerR2H1.ball T n ⊆ KleinerR2H1.ball S (L₂ * n) := fun x hx => by
        rw [KleinerR2H1.mem_ball_iff hsymT hgenT] at hx
        rw [KleinerR2H1.mem_ball_iff hsymS hgenS]
        exact (hlip2 x).trans (Nat.mul_le_mul_left L₂ hx)
      have hcard1 : ((KleinerR2H1.ball T n).card : ℝ) ≤
          ((KleinerR2H1.ball S (L₂ * n)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hcard2 : ((KleinerR2H1.ball S (L₂ * n)).card : ℝ) ≤ C_p * ((L₂ * n : ℕ) : ℝ) ^ d_p := by
        rw [← KleinerR2H1.ncard_wordLength_eq_ball_card hsymS hgenS]
        exact hCp (L₂ * n) (Nat.mul_pos hL₂ hn1)
      have hpow : ((n : ℝ) ^ d_p) ≤ ((n + 1 : ℕ) : ℝ) ^ d := by
        have h1 : (n : ℝ) ^ d_p ≤ ((n + 1 : ℕ) : ℝ) ^ d_p :=
          pow_le_pow_left₀ (Nat.cast_nonneg n) (by push_cast; linarith) d_p
        have h2 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h3 : ((n + 1 : ℕ) : ℝ) ^ d_p ≤ ((n + 1 : ℕ) : ℝ) ^ d :=
          pow_le_pow_right₀ h2 (Nat.le_succ d_p)
        exact h1.trans h3
      calc ((KleinerR2H1.ball T n).card : ℝ)
          ≤ C_p * ((L₂ * n : ℕ) : ℝ) ^ d_p := hcard1.trans hcard2
        _ = (C_p * (L₂ : ℝ) ^ d_p) * (n : ℝ) ^ d_p := by push_cast; rw [mul_pow]; ring
        _ ≤ C_vol * ((n + 1 : ℕ) : ℝ) ^ d :=
            mul_le_mul (le_max_right _ _) hpow (by positivity) (by linarith)
  have hfinT : FiniteDimensional ℝ (Submodule.span ℝ (OMA.S_arxiv_1906_04971.harmonicFunctions T μ)) :=
    KleinerR2H1.kleiner_main_with_pos_gen T hsymT hgenT μ hadm.1 hadm.2.1 hadm.2.2.2.1
      hε' hexpT hcT_pos hT_pos hCvol_ge1 (by omega) hvolT
  have hsub_harm : OMA.S_arxiv_1906_04971.harmonicFunctions S μ ⊆
      OMA.S_arxiv_1906_04971.harmonicFunctions T μ := by
    intro f ⟨hharm, Cf, hCf_pos, hCf⟩
    refine ⟨hharm, Cf * (L₂ : ℝ), mul_pos hCf_pos (by exact_mod_cast hL₂), fun x => ?_⟩
    have h1 : (OMA.S_arxiv_1906_04971.wordLength S x : ℝ) ≤
        (L₂ : ℝ) * (OMA.S_arxiv_1906_04971.wordLength T x : ℝ) := by exact_mod_cast hlip2 x
    have hL2_ge1 : (1 : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast hL₂
    calc |f x| ≤ Cf * (1 + (OMA.S_arxiv_1906_04971.wordLength S x : ℝ)) := hCf x
      _ ≤ Cf * ((L₂ : ℝ) + (L₂ : ℝ) * (OMA.S_arxiv_1906_04971.wordLength T x : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hCf_pos.le
      _ = Cf * (L₂ : ℝ) * (1 + (OMA.S_arxiv_1906_04971.wordLength T x : ℝ)) := by ring
  exact Submodule.finiteDimensional_of_le (Submodule.span_mono hsub_harm)
