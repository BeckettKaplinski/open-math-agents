import OMAStatements.S_mo_68365_c2

/-!
# Proof of Branden's matrix interlacing characterization (MO 68365, arXiv:1410.6601)

Proves all six conjuncts of the statement theorem:
1. Elementary `RealRooted`, `Nonnegative`, and `sortedRoots` API, plus Laguerre's
   inequality `P'(x)^2 >= P(x) * P''(x)` for real-rooted polynomials.
2. Root-list insertion/deletion preservation of `Interleaves` (`p << q`), giving
   common-factor multiplication and division.
3. Chudnovsky-Seymour theorem (arXiv:1410.6601, Theorem 7.8): pairwise proper
   common interleavers yield a global common interleaver via 1D Helly, and any
   nonnegative combination of polynomials sharing a proper common interleaver is
   real-rooted via common-root removal and sign alternation (IVT).
4. Branden Lemma 8.3 (`pbfg`) and Lemma 8.4 (`pblm`): the forward direction uses
   `f << g -> g << X * f` and Chudnovsky-Seymour; the converse uses Horner
   coefficient-limit compactness (for degree bounds and root-count upper bounds)
   together with Laguerre's inequality and IVT.
5. Branden Theorem 8.5 (`pbinchar`), all-iterate equivalence (`G^j` for all `j`),
   the `1 x 1` case, Corollary 8.6 (`TP_2` real matrices), and Corollary 8.7
   (`G_lambda` matrices).

Source: https://mathoverflow.net/questions/68365
Reference: Petter Branden, Unimodality, log-concavity, real-rootedness and
beyond, arXiv:1410.6601 (Sections 7 and 8).
Credit: @yhay81
-/

open Polynomial Filter Topology
open scoped BigOperators

namespace OMA.P_mo_68365_c2

open OMA.S_mo_68365_c2
open scoped Classical

private lemma leadingCoeff_C_mul' (a : ℝ) (p : ℝ[X]) :
    (C a * p).leadingCoeff = a * p.leadingCoeff := by
  rw [leadingCoeff_mul, leadingCoeff_C]

private lemma linear_natDegree_eq_one {a b : ℝ} (ha : a ≠ 0) :
    (C a * X + C b).natDegree = 1 :=
  le_antisymm
    (le_trans (natDegree_add_le _ _) (max_le (le_trans (natDegree_C_mul_le _ _) natDegree_X_le) (by simp)))
    (le_natDegree_of_ne_zero (by simp [ha]))

private lemma linear_leadingCoeff {a b : ℝ} (ha : a ≠ 0) :
    (C a * X + C b).leadingCoeff = a := by
  rw [leadingCoeff, linear_natDegree_eq_one ha]; simp

private lemma coeff_comp_CR_X (p : ℝ[X]) (R : ℝ) (j : ℕ) :
    (p.comp (C R * X)).coeff j = p.coeff j * R ^ j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, add_mul]
  | monomial i a =>
    simp only [monomial_comp, mul_pow, coeff_C_mul, coeff_X_pow, coeff_monomial, ← map_pow]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]

private lemma tendsto_nat_add_two_zpow (m : ℤ) (hm : m < 0) :
    Tendsto (fun n : ℕ => ((n + 2 : ℝ)) ^ m) atTop (𝓝 0) := by
  have hev : ∀ n : ℕ, ((n + 2 : ℝ)) ^ m = (1 / ((n : ℝ) + 2)) ^ ((-m).toNat) := fun n => by
    rw [one_div, inv_pow, ← zpow_natCast, show (((-m).toNat : ℕ) : ℤ) = -m by omega, ← zpow_neg, neg_neg]
  simp_rw [hev]
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  simpa [zero_pow (show (-m).toNat ≠ 0 by omega)] using h0.pow ((-m).toNat)

private lemma realRooted_of_natDegree_le_one {p : ℝ[X]} (h : p.natDegree ≤ 1) : RealRooted p := by
  have hlin : ∀ a b : ℝ, RealRooted (C a * X + C b) := fun a b => by
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb; simp [RealRooted]
      · right; intro z hz; simp only [Polynomial.map_C, eval_C, map_zero, zero_mul, zero_add] at hz
        exact absurd (Complex.ofReal_eq_zero.mp hz) hb
    · right; intro z hz
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        eval_add, eval_mul, eval_C, eval_X] at hz
      have hza : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
      have : z = ((-b / a : ℝ) : ℂ) := by push_cast; field_simp [hza]; linear_combination hz
      simp [this]
  have heq : p = C (p.coeff 1) * X + C (p.coeff 0) := by
    ext j; rcases j with _ | _ | j
    · simp
    · simp
    · simp [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j + 2)]
  rw [heq]; exact hlin _ _

private lemma list_sum_eq_zero_of_nonneg {l : List ℝ} (hnn : ∀ x ∈ l, 0 ≤ x)
    (h0 : l.sum = 0) : ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons] at h0
    have ha := hnn a (by simp)
    have ht := List.sum_nonneg fun x hx => hnn x (List.mem_cons_of_mem a hx)
    intro x hx; rcases List.mem_cons.mp hx with rfl | hxt
    · linarith
    · exact ih (fun y hy => hnn y (by simp [hy])) (by linarith) x hxt

private lemma fin_sum_eq_list_sum {n : ℕ} (f : Fin n → ℝ[X]) :
    (∑ i : Fin n, f i) = ((List.finRange n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    rw [ih (fun i => f i.succ)]; rfl

private lemma fin_prod_eq_list_prod {n : ℕ} (f : Fin n → ℝ[X]) :
    (∏ i : Fin n, f i) = ((List.finRange n).map f).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    rw [ih (fun i => f i.succ)]; rfl

private lemma eventually_finset_all {ι : Type*} (s : Finset ι) {p : ι → ℕ → Prop}
    (h : ∀ i ∈ s, ∀ᶠ n in atTop, p i n) : ∀ᶠ n in atTop, ∀ i ∈ s, p i n := by
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ hi => by simp at hi
  | insert a t hat ih =>
    filter_upwards [h a (Finset.mem_insert_self a t),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)] with n ha ht i hi
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact ha
    · exact ht i hit

private lemma finset_filter_list_sum {α : Type*} (l : List α) (f : α → ℝ[X]) :
    (l.map f).sum = ((l.filter fun i => decide (f i ≠ 0)).map f).sum := by
  induction l with
  | nil => simp
  | cons a t iht =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs with h
    · simp [iht]
    · have h0 : f a = 0 := by simpa using h
      rw [h0, zero_add, iht]

/-! ### Part 1: Basic `RealRooted`, `Nonnegative`, `sortedRoots` -/

private lemma realRooted_zero : RealRooted 0 := Or.inl rfl

private lemma realRooted_C (c : ℝ) : RealRooted (C c) := by
  by_cases hc : c = 0
  · subst hc; simp [RealRooted]
  · right; intro z hz
    simp only [Polynomial.map_C, eval_C] at hz
    exact absurd (Complex.ofReal_eq_zero.mp hz) hc

private lemma realRooted_X : RealRooted X := by
  right; intro z hz
  simp only [Polynomial.map_X, eval_X] at hz
  simp [hz]

private lemma realRooted_X_sub_C (r : ℝ) : RealRooted (X - C r) := by
  right; intro z hz
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C] at hz
  have hzr : z = (r : ℂ) := sub_eq_zero.mp hz
  simp [hzr]

private lemma realRooted_mul {p q : ℝ[X]} (hp : RealRooted p) (hq : RealRooted q) :
    RealRooted (p * q) := by
  rcases hp with rfl | hp
  · simp [RealRooted]
  rcases hq with rfl | hq
  · simp [RealRooted]
  right; intro z hz
  rw [Polynomial.map_mul, eval_mul, mul_eq_zero] at hz
  exact hz.elim (hp z) (hq z)

private lemma realRooted_pow {p : ℝ[X]} (hp : RealRooted p) (k : ℕ) : RealRooted (p ^ k) := by
  induction k with
  | zero => simpa using realRooted_C 1
  | succ k ih => rw [pow_succ]; exact realRooted_mul ih hp

private lemma realRooted_linear (a b : ℝ) : RealRooted (C a * X + C b) := by
  by_cases ha : a = 0
  · subst ha; simpa using realRooted_C b
  · right; intro z hz
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      eval_add, eval_mul, eval_C, eval_X] at hz
    have hza : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    have : z = ((-b / a : ℝ) : ℂ) := by
      push_cast; field_simp [hza]; linear_combination hz
    simp [this]

private lemma realRooted_list_prod {l : List ℝ[X]} (hl : ∀ p ∈ l, RealRooted p) :
    RealRooted l.prod := by
  induction l with
  | nil => simpa using realRooted_C 1
  | cons a t ih =>
    simp only [List.prod_cons]
    exact realRooted_mul (hl a (by simp)) (ih fun p hp => hl p (by simp [hp]))

private lemma realRooted_of_dvd {p q : ℝ[X]} (hp : RealRooted p) (hp0 : p ≠ 0) (h : q ∣ p) :
    RealRooted q := by
  rcases hp with rfl | hp
  · exact absurd rfl hp0
  obtain ⟨r, hr⟩ := h
  right; intro z hz
  apply hp z
  rw [hr, Polynomial.map_mul, eval_mul, hz, zero_mul]

private lemma realRooted_of_comp_linear {p : ℝ[X]} (hp : RealRooted p) {a b : ℝ} (ha : a ≠ 0) :
    RealRooted (p.comp (C a * X + C b)) := by
  rcases hp with rfl | hp
  · simp [RealRooted]
  right; intro z hz
  rw [Polynomial.map_comp, eval_comp] at hz
  have him : (((C a * X + C b).map (algebraMap ℝ ℂ)).eval z).im = 0 := hp _ hz
  have hsimp : (((C a * X + C b).map (algebraMap ℝ ℂ)).eval z) = (a : ℂ) * z + (b : ℂ) := by
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  rw [hsimp] at him
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at him
  exact (mul_eq_zero.mp him).resolve_left ha

private lemma realRooted_iff_splits {p : ℝ[X]} : RealRooted p ↔ p = 0 ∨ p.Splits := by
  constructor
  · intro hp
    rcases hp with rfl | hp
    · exact Or.inl rfl
    right
    by_cases hp0 : p = 0
    · subst hp0; exact Splits.zero
    suffices ∀ n (q : ℝ[X]), q.natDegree = n → q ≠ 0 →
        (∀ z : ℂ, (q.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0) → q.Splits by
      exact this p.natDegree p rfl hp0 hp
    intro n
    induction n with
    | zero =>
      intro q hdeg _ _
      rw [eq_C_of_natDegree_eq_zero hdeg]
      exact Splits.C _
    | succ n ih =>
      intro q hdeg hq0 hq
      have hcd : (q.map (algebraMap ℝ ℂ)).natDegree = n + 1 := by
        rw [natDegree_map_eq_of_injective Complex.ofReal_injective, hdeg]
      have hnd : 0 < (q.map (algebraMap ℝ ℂ)).degree := by
        rw [degree_eq_natDegree (Polynomial.map_ne_zero hq0), hcd]
        exact_mod_cast Nat.succ_pos n
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (q.map (algebraMap ℝ ℂ)) (ne_of_gt hnd)
      have him : z.im = 0 := hq z hz
      have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
      have hroot : q.IsRoot z.re := by
        rw [IsRoot.def]
        have : ((q.eval z.re : ℝ) : ℂ) = 0 := by
          have h1 : (q.map (algebraMap ℝ ℂ)).eval (z.re : ℂ) = 0 := by
            rw [← hzr]; exact hz
          have h2 : (q.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ z.re) = algebraMap ℝ ℂ (q.eval z.re) := by
            rw [eval_map, Polynomial.eval₂_hom]
          rw [show (z.re : ℂ) = algebraMap ℝ ℂ z.re from rfl, h2] at h1
          exact h1
        exact Complex.ofReal_eq_zero.mp this
      obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr hroot
      have hr0 : r ≠ 0 := by intro h0; subst h0; simp at hr; exact hq0 hr
      have hrdeg : r.natDegree = n := by
        have := congrArg natDegree hr
        rw [natDegree_mul (X_sub_C_ne_zero _) hr0, natDegree_X_sub_C, hdeg] at this
        omega
      have hr_rr : ∀ w : ℂ, (r.map (algebraMap ℝ ℂ)).eval w = 0 → w.im = 0 := by
        intro w hw; apply hq w
        rw [hr, Polynomial.map_mul, eval_mul, hw, mul_zero]
      rw [hr]
      exact (Splits.X_sub_C _).mul (ih r hrdeg hr0 hr_rr)
  · rintro (rfl | hs)
    · exact Or.inl rfl
    by_cases hp0 : p = 0
    · exact Or.inl hp0
    right; intro z hz
    rw [hs.eq_prod_roots, Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C] at hz
    have hlc : ((p.leadingCoeff : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp0)
    have hprod : ((p.roots.map fun r => X - C r).prod.map (algebraMap ℝ ℂ)).eval z = 0 :=
      (mul_eq_zero.mp hz).resolve_left hlc
    rw [eval_map, eval₂_multiset_prod, Multiset.prod_eq_zero_iff] at hprod
    simp only [Multiset.mem_map] at hprod
    obtain ⟨_, ⟨r, _, rfl⟩, hr0⟩ := hprod
    simp only [eval₂_sub, eval₂_X, eval₂_C] at hr0
    have hzr : z = (r : ℂ) := sub_eq_zero.mp hr0
    simp [hzr]

private lemma realRooted_roots_card {p : ℝ[X]} (hp : RealRooted p) (hp0 : p ≠ 0) :
    p.roots.card = p.natDegree := by
  have hs := (realRooted_iff_splits.mp hp).resolve_left hp0
  exact splits_iff_card_roots.mp hs

private lemma sortedRoots_length {p : ℝ[X]} (hp : RealRooted p) (hp0 : p ≠ 0) :
    (sortedRoots p).length = p.natDegree := by
  unfold sortedRoots
  rw [Multiset.length_sort, realRooted_roots_card hp hp0]

private lemma sortedRoots_pairwise (p : ℝ[X]) : (sortedRoots p).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort p.roots (· ≥ ·)

private lemma sortedRoots_coe (p : ℝ[X]) : (sortedRoots p : Multiset ℝ) = p.roots :=
  Multiset.sort_eq p.roots (· ≥ ·)

private lemma realRooted_eq_prod_sortedRoots {p : ℝ[X]} (hp : RealRooted p) :
    p = C p.leadingCoeff * ((sortedRoots p).map fun r => X - C r).prod := by
  rcases realRooted_iff_splits.mp hp with rfl | hs
  · simp
  conv_lhs => rw [hs.eq_prod_roots]
  congr 1
  have h := congrArg (fun m : Multiset ℝ => (m.map fun r => X - C r).prod) (sortedRoots_coe p)
  simpa using h.symm

private lemma realRooted_eval_eq_prod_sortedRoots {p : ℝ[X]} (hp : RealRooted p) (x : ℝ) :
    p.eval x = p.leadingCoeff * ((sortedRoots p).map fun r => x - r).prod := by
  conv_lhs => rw [realRooted_eq_prod_sortedRoots hp]
  rw [eval_mul, eval_C, eval_list_prod, List.map_map]
  congr 1
  simp [Function.comp_def]

private lemma sortedRoots_eq_of_eq_prod {p : ℝ[X]} {c : ℝ} {l : List ℝ}
    (hc : c ≠ 0) (hl : l.Pairwise (· ≥ ·))
    (hp : p = C c * (l.map fun r => X - C r).prod) :
    sortedRoots p = l := by
  have hroots_list : ∀ m : List ℝ, ((m.map fun r => X - C r).prod).roots = (m : Multiset ℝ) := by
    intro m; induction m with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons]
      have ht0 : (t.map fun r => X - C r).prod ≠ 0 :=
        List.prod_ne_zero fun hmem => by
          rw [List.mem_map] at hmem; obtain ⟨r, _, hr⟩ := hmem; exact X_sub_C_ne_zero r hr
      rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero a) ht0), roots_X_sub_C, ih]; rfl
  have hroots : p.roots = (l : Multiset ℝ) := by
    rw [hp, roots_C_mul _ hc, hroots_list l]
  unfold sortedRoots
  rw [hroots]
  have hsort : ∀ m : List ℝ, m.Pairwise (· ≥ ·) → Multiset.sort (m : Multiset ℝ) (· ≥ ·) = m := by
    intro m hm
    exact List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hm
      (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))
  exact hsort l hl

private lemma sortedRoots_eq_nil_of_natDegree_zero {p : ℝ[X]} (h : p.natDegree = 0) :
    sortedRoots p = [] := by
  have hcard : p.roots.card = 0 := Nat.eq_zero_of_le_zero (h ▸ card_roots' p)
  have hr0 : p.roots = 0 := Multiset.card_eq_zero.mp hcard
  unfold sortedRoots; rw [hr0]; simp

private lemma nonneg_zero : Nonnegative 0 := fun _ => by simp

private lemma nonneg_C {c : ℝ} (hc : 0 ≤ c) : Nonnegative (C c) := fun j => by
  rw [coeff_C]; split_ifs <;> linarith

private lemma nonneg_X : Nonnegative X := fun j => by
  rw [coeff_X]; split_ifs <;> norm_num

private lemma nonneg_add {p q : ℝ[X]} (hp : Nonnegative p) (hq : Nonnegative q) :
    Nonnegative (p + q) := fun j => by
  rw [coeff_add]; exact add_nonneg (hp j) (hq j)

private lemma nonneg_mul {p q : ℝ[X]} (hp : Nonnegative p) (hq : Nonnegative q) :
    Nonnegative (p * q) := fun j => by
  rw [coeff_mul]; exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

private lemma nonneg_pow {p : ℝ[X]} (hp : Nonnegative p) (k : ℕ) : Nonnegative (p ^ k) := by
  induction k with
  | zero => simpa using nonneg_C zero_le_one
  | succ k ih => rw [pow_succ]; exact nonneg_mul ih hp

private lemma nonneg_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, Nonnegative (f i)) : Nonnegative (∑ i ∈ s, f i) := fun j => by
  rw [finsetSum_coeff]; exact Finset.sum_nonneg fun i hi => hf i hi j

private lemma nonneg_lc_pos {p : ℝ[X]} (hp : Nonnegative p) (hp0 : p ≠ 0) :
    0 < p.leadingCoeff := by
  have hge : 0 ≤ p.leadingCoeff := hp p.natDegree
  exact lt_of_le_of_ne hge (Ne.symm (leadingCoeff_ne_zero.mpr hp0))

private lemma nonneg_eval_pos_of_pos {p : ℝ[X]} (hp : Nonnegative p) (hp0 : p ≠ 0) {x : ℝ}
    (hx : 0 < x) : 0 < p.eval x := by
  rw [eval_eq_sum_range]
  have hmem : p.natDegree ∈ Finset.range (p.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hp i) (pow_nonneg hx.le i)) ⟨p.natDegree, hmem, ?_⟩
  exact mul_pos (nonneg_lc_pos hp hp0) (pow_pos hx _)

private lemma nonneg_root_nonpos {p : ℝ[X]} (hp : Nonnegative p) (hp0 : p ≠ 0) {r : ℝ}
    (hr : p.eval r = 0) : r ≤ 0 := by
  by_contra hpos; push Not at hpos
  exact absurd hr (ne_of_gt (nonneg_eval_pos_of_pos hp hp0 hpos))

private lemma nonneg_div_X {p : ℝ[X]} (hp : Nonnegative p) (h0 : p.eval 0 = 0) :
    Nonnegative (p /ₘ X) := by
  have heq : X * (p /ₘ X) = p := by
    have := mul_divByMonic_eq_iff_isRoot (p := p) (a := 0)
    simpa using this.mpr h0
  intro j
  have := congrArg (coeff · (j + 1)) heq
  rw [coeff_X_mul] at this
  rw [this]; exact hp (j + 1)

/-! ### Part 2: Laguerre's inequality `P'(x)^2 >= P(x) * P''(x)` for real-rooted polynomials -/

private lemma laguerre_monic_list (l : List ℝ) (x : ℝ) :
    let P : ℝ[X] := (l.map fun r => X - C r).prod
    0 ≤ (P.derivative.eval x) ^ 2 - P.eval x * P.derivative.derivative.eval x := by
  induction l with
  | nil => simp
  | cons r t ih =>
    dsimp only at ih ⊢
    set Q : ℝ[X] := (t.map fun r => X - C r).prod
    have hP : ((r :: t).map fun r => X - C r).prod = (X - C r) * Q := by simp [Q]
    rw [hP]
    have hd1 : ((X - C r) * Q).derivative = Q + (X - C r) * Q.derivative := by
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    have hd2 : ((X - C r) * Q).derivative.derivative =
        2 * Q.derivative + (X - C r) * Q.derivative.derivative := by
      rw [hd1, derivative_add, derivative_mul, derivative_sub, derivative_X, derivative_C,
        sub_zero, one_mul]
      ring
    rw [hd2, hd1]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_ofNat]
    have hident :
        (Q.eval x + (x - r) * Q.derivative.eval x) ^ 2 -
          (x - r) * Q.eval x * (2 * Q.derivative.eval x + (x - r) * Q.derivative.derivative.eval x) =
        (Q.eval x) ^ 2 +
          (x - r) ^ 2 * ((Q.derivative.eval x) ^ 2 - Q.eval x * Q.derivative.derivative.eval x) := by
      ring
    rw [hident]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ih)

private lemma laguerre_ineq {p : ℝ[X]} (hp : RealRooted p) (x : ℝ) :
    p.eval x * p.derivative.derivative.eval x ≤ (p.derivative.eval x) ^ 2 := by
  have hp_eq := realRooted_eq_prod_sortedRoots hp
  set P : ℝ[X] := ((sortedRoots p).map fun r => X - C r).prod
  have hlag := laguerre_monic_list (sortedRoots p) x
  have h1 : p.derivative = C p.leadingCoeff * P.derivative := by
    conv_lhs => rw [hp_eq]
    simp [P]
  have h2 : p.derivative.derivative = C p.leadingCoeff * P.derivative.derivative := by
    rw [h1, derivative_C_mul]
  have hev : p.eval x = p.leadingCoeff * P.eval x := by
    conv_lhs => rw [hp_eq]; simp [P]
  have hd1 : p.derivative.eval x = p.leadingCoeff * P.derivative.eval x := by
    rw [h1]; simp
  have hd2 : p.derivative.derivative.eval x = p.leadingCoeff * P.derivative.derivative.eval x := by
    rw [h2]; simp
  rw [hev, hd1, hd2]
  have : 0 ≤ p.leadingCoeff ^ 2 *
      ((P.derivative.eval x) ^ 2 - P.eval x * P.derivative.derivative.eval x) :=
    mul_nonneg (sq_nonneg _) hlag
  linarith

/-! ### Part 3: List-level interlacing, insertion, deletion, and multiplication -/

private def ListInterleaves (α β : List ℝ) : Prop :=
  α.length ≤ β.length ∧ β.length ≤ α.length + 1 ∧
  (∀ (k : ℕ) (hα : k < α.length) (hβ : k < β.length), α[k] ≤ β[k]) ∧
  (∀ (k : ℕ) (hα : k < α.length) (hβ : k + 1 < β.length), β[k + 1] ≤ α[k])

private lemma listInterleaves_refl (α : List ℝ) (h : α.Pairwise (· ≥ ·)) :
    ListInterleaves α α :=
  ⟨le_rfl, Nat.le_succ _, fun _ _ _ => le_rfl, fun k hα hβ =>
    (List.pairwise_iff_getElem.mp h) k (k + 1) hα hβ (Nat.lt_succ_self k)⟩

private noncomputable def insertDesc (r : ℝ) : List ℝ → List ℝ
  | [] => [r]
  | a :: t => if a ≤ r then r :: a :: t else a :: insertDesc r t

private lemma insertDesc_length (r : ℝ) (l : List ℝ) :
    (insertDesc r l).length = l.length + 1 := by
  induction l with
  | nil => simp [insertDesc]
  | cons a t ih => unfold insertDesc; split_ifs <;> simp [ih]

private lemma insertDesc_perm (r : ℝ) (l : List ℝ) :
    (insertDesc r l).Perm (r :: l) := by
  induction l with
  | nil => simp [insertDesc]
  | cons a t ih =>
    unfold insertDesc; split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons a).trans (List.Perm.swap r a t)

private lemma insertDesc_pairwise (r : ℝ) (l : List ℝ) (hl : l.Pairwise (· ≥ ·)) :
    (insertDesc r l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [insertDesc]
  | cons a t ih =>
    unfold insertDesc; split_ifs with h
    · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, hl⟩
      rcases List.mem_cons.mp hb with rfl | hbt
      · exact h
      · exact le_trans ((List.pairwise_cons.mp hl).1 b hbt) h
    · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih hl.of_cons⟩
      have hmem : b = r ∨ b ∈ t := by
        have := (insertDesc_perm r t).subset hb; simpa using this
      rcases hmem with rfl | hbt
      · linarith
      · exact (List.pairwise_cons.mp hl).1 b hbt

private lemma insertDesc_spec (r : ℝ) (l : List ℝ) (hl : l.Pairwise (· ≥ ·)) :
    ∃ (i : ℕ) (hi : i ≤ l.length),
      (∀ (k : ℕ) (hk : k < i) (hkl : k < l.length), r < l[k]) ∧
      (∀ (k : ℕ) (hk : i ≤ k) (hkl : k < l.length), l[k] ≤ r) ∧
      (∀ (k : ℕ) (hk : k < (insertDesc r l).length),
        (insertDesc r l)[k] =
          if h1 : k < i then l[k]'(by omega)
          else if h2 : k = i then r
          else l[k - 1]'(by have := insertDesc_length r l; omega)) := by
  induction l with
  | nil =>
    refine ⟨0, le_rfl, fun _ hk => by omega, fun _ _ hkl => by simp at hkl, fun k hk => ?_⟩
    have hk0 : k = 0 := by simp [insertDesc] at hk; omega
    subst hk0; simp [insertDesc]
  | cons a t ih =>
    unfold insertDesc; split_ifs with h
    · refine ⟨0, Nat.zero_le _, fun _ hk => by omega, fun k _ hkl => ?_, fun k hk => ?_⟩
      · cases k with
        | zero => exact h
        | succ k =>
          have hmem : t[k]'(by simp at hkl; omega) ∈ t := List.getElem_mem _
          exact le_trans ((List.pairwise_cons.mp hl).1 _ hmem) h
      · cases k with
        | zero => simp
        | succ k => simp
    · obtain ⟨i, hi, hlt, hge, hget⟩ := ih hl.of_cons
      refine ⟨i + 1, by simp; omega, fun k hk hkl => ?_, fun k hk hkl => ?_, fun k hk => ?_⟩
      · cases k with
        | zero => simp; linarith
        | succ k => simpa using hlt k (by omega) (by simp at hkl; omega)
      · cases k with
        | zero => omega
        | succ k => simpa using hge k (by omega) (by simp at hkl; omega)
      · cases k with
        | zero => simp
        | succ k =>
          have hk' : k < (insertDesc r t).length := by simp at hk; omega
          simp only [List.getElem_cons_succ, Nat.succ_lt_succ_iff, Nat.succ.injEq,
            Nat.add_sub_cancel]
          rw [hget k hk']
          split_ifs with h1 h2
          · rfl
          · rfl
          · cases k with
            | zero => omega
            | succ k' => rfl

private lemma listInterleaves_insertDesc (r : ℝ) {α β : List ℝ}
    (hαs : α.Pairwise (· ≥ ·)) (hβs : β.Pairwise (· ≥ ·))
    (h : ListInterleaves α β) :
    ListInterleaves (insertDesc r α) (insertDesc r β) := by
  obtain ⟨hlen1, hlen2, hle1, hle2⟩ := h
  obtain ⟨i, hi, hαlt, hαge, hαget⟩ := insertDesc_spec r α hαs
  obtain ⟨j, hj, hβlt, hβge, hβget⟩ := insertDesc_spec r β hβs
  have hij : i ≤ j := by
    by_contra hgt; push Not at hgt
    have hjα : j < α.length := by omega
    have hjβ : j < β.length := by omega
    linarith [hαlt j hgt hjα, hle1 j hjα hjβ, hβge j le_rfl hjβ]
  have hji : j ≤ i + 1 := by
    by_contra hgt; push Not at hgt
    have hiα : i < α.length := by omega
    have hiβ : i + 1 < β.length := by omega
    linarith [hβlt (i + 1) hgt hiβ, hle2 i hiα hiβ, hαge i le_rfl hiα]
  have hαlen := insertDesc_length r α
  have hβlen := insertDesc_length r β
  refine ⟨by omega, by omega, fun k hkα hkβ => ?_, fun k hkα hkβ => ?_⟩
  · rw [hαget k (by omega), hβget k (by omega)]
    by_cases h1 : k < i
    · rw [dif_pos h1, dif_pos (by omega)]; exact hle1 k (by omega) (by omega)
    · rw [dif_neg h1]
      by_cases h2 : k = i
      · rw [dif_pos h2]
        by_cases h3 : k < j
        · rw [dif_pos h3]; exact le_of_lt (hβlt k h3 (by omega))
        · rw [dif_neg h3, dif_pos (by omega)]
      · rw [dif_neg h2, dif_neg (by omega)]
        by_cases h3 : k = j
        · rw [dif_pos h3]; exact hαge (k - 1) (by omega) (by omega)
        · rw [dif_neg h3]; exact hle1 (k - 1) (by omega) (by omega)
  · rw [hαget k (by omega), hβget (k + 1) (by omega)]
    by_cases h1 : k < i
    · rw [dif_pos h1]
      by_cases h2 : k + 1 < j
      · rw [dif_pos h2]; exact hle2 k (by omega) (by omega)
      · rw [dif_neg h2]
        by_cases h3 : k + 1 = j
        · rw [dif_pos h3]; exact le_of_lt (hαlt k h1 (by omega))
        · omega
    · rw [dif_neg h1]
      by_cases h2 : k = i
      · rw [dif_pos h2, dif_neg (by omega)]
        by_cases h3 : k + 1 = j
        · rw [dif_pos h3]
        · rw [dif_neg h3]; simpa using hβge k (by omega) (by omega)
      · rw [dif_neg h2, dif_neg (by omega), dif_neg (by omega)]
        simpa only [Nat.add_sub_cancel, Nat.sub_add_cancel (by omega : 1 ≤ k)] using
          hle2 (k - 1) (by omega) (by omega)

private lemma list_erase_spec (r : ℝ) (l : List ℝ) (hl : l.Pairwise (· ≥ ·)) (hmem : r ∈ l) :
    ∃ (i : ℕ) (hi : i < l.length),
      l[i]'hi = r ∧
      (∀ (k : ℕ) (hk : k < i) (hkl : k < l.length), r < l[k]) ∧
      (∀ (k : ℕ) (hk : i ≤ k) (hkl : k < l.length), l[k] ≤ r) ∧
      (l.erase r).length = l.length - 1 ∧
      (∀ (k : ℕ) (hk : k + 1 < l.length),
        (l.erase r)[k]'(by rw [List.length_erase_of_mem hmem]; omega) =
          if h1 : k < i then l[k]'(by omega) else l[k + 1]'(by omega)) := by
  induction l with
  | nil => simp at hmem
  | cons a t ih =>
    by_cases har : a = r
    · subst har
      have heq : (a :: t).erase a = t := by simp
      refine ⟨0, Nat.zero_lt_succ _, rfl, fun _ hk => by omega, fun k _ hkl => ?_,
        by simp [heq], fun k hk => by simp [heq]⟩
      cases k with
      | zero => exact le_rfl
      | succ k => exact (List.pairwise_cons.mp hl).1 _ (List.getElem_mem _)
    · have hmt : r ∈ t := (List.mem_cons.mp hmem).resolve_left (Ne.symm har)
      have hgt : r < a := lt_of_le_of_ne ((List.pairwise_cons.mp hl).1 r hmt) (Ne.symm har)
      have heq : (a :: t).erase r = a :: t.erase r := by
        simp [show (a == r) = false by simp [har]]
      obtain ⟨i, hi, hli, hlt, hge, hlen, hget⟩ := ih hl.of_cons hmt
      refine ⟨i + 1, by simp; omega, by simpa using hli, fun k hk hkl => ?_,
        fun k hk hkl => ?_, by simp [heq, hlen]; exact Nat.sub_add_cancel (List.length_pos_of_mem hmt), fun k hk => ?_⟩
      · cases k with
        | zero => exact hgt
        | succ k => simpa using hlt k (by omega) (by simp at hkl; omega)
      · cases k with
        | zero => omega
        | succ k => simpa using hge k (by omega) (by simp at hkl; omega)
      · cases k with
        | zero => simp [heq]
        | succ k =>
          have hk' : k + 1 < t.length := by simp at hk; omega
          simp only [heq, List.getElem_cons_succ, Nat.succ_lt_succ_iff]
          exact hget k hk'

private lemma listInterleaves_erase (r : ℝ) {α β : List ℝ}
    (hαs : α.Pairwise (· ≥ ·)) (hβs : β.Pairwise (· ≥ ·))
    (hrα : r ∈ α) (hrβ : r ∈ β) (h : ListInterleaves α β) :
    ListInterleaves (α.erase r) (β.erase r) := by
  obtain ⟨hlen1, hlen2, hle1, hle2⟩ := h
  obtain ⟨i, hi, hαi, hαlt, hαge, hαlen, hαget⟩ := list_erase_spec r α hαs hrα
  obtain ⟨j, hj, hβj, hβlt, hβge, hβlen, hβget⟩ := list_erase_spec r β hβs hrβ
  have hij : i ≤ j := by
    by_contra hgt; push Not at hgt
    linarith [hαlt j hgt (by omega), hle1 j (by omega) hj, hβj]
  have hji : j ≤ i + 1 := by
    by_contra hgt; push Not at hgt
    linarith [hβlt (i + 1) hgt (by omega), hle2 i hi (by omega), hαi]
  refine ⟨by omega, by omega, fun k hkα hkβ => ?_, fun k hkα hkβ => ?_⟩
  · rw [hαget k (by omega), hβget k (by omega)]
    by_cases h1 : k < i
    · rw [dif_pos h1, dif_pos (by omega)]; exact hle1 k (by omega) (by omega)
    · rw [dif_neg h1]
      by_cases h2 : k < j
      · rw [dif_pos h2]
        exact le_trans (hαge (k + 1) (by omega) (by omega)) (le_of_lt (hβlt k h2 (by omega)))
      · rw [dif_neg h2]; exact hle1 (k + 1) (by omega) (by omega)
  · rw [hαget k (by omega), hβget (k + 1) (by omega)]
    by_cases h1 : k < i
    · rw [dif_pos h1]
      by_cases h2 : k + 1 < j
      · rw [dif_pos h2]; exact hle2 k (by omega) (by omega)
      · rw [dif_neg h2]
        exact le_trans (hβge (k + 2) (by omega) (by omega)) (le_of_lt (hαlt k h1 (by omega)))
    · rw [dif_neg h1, dif_neg (by omega)]; exact hle2 (k + 1) (by omega) (by omega)

private lemma list_erase_pairwise (r : ℝ) {l : List ℝ} (hl : l.Pairwise (· ≥ ·)) :
    (l.erase r).Pairwise (· ≥ ·) :=
  hl.sublist (List.erase_sublist ..)

private lemma sortedRoots_mul_eq_insertDesc {p : ℝ[X]} (hp : RealRooted p) (hp0 : p ≠ 0) (r : ℝ) :
    sortedRoots ((X - C r) * p) = insertDesc r (sortedRoots p) := by
  have heq : (X - C r) * p =
      C p.leadingCoeff * ((insertDesc r (sortedRoots p)).map fun a => X - C a).prod := by
    have hp_eq := realRooted_eq_prod_sortedRoots hp
    have hperm : ((insertDesc r (sortedRoots p)).map fun a => X - C a).prod =
        (X - C r) * ((sortedRoots p).map fun a => X - C a).prod := by
      have h := ((insertDesc_perm r (sortedRoots p)).map fun a => X - C a).prod_eq
      simpa using h
    rw [hperm]; conv_lhs => rw [hp_eq]
    ring
  exact sortedRoots_eq_of_eq_prod (leadingCoeff_ne_zero.mpr hp0)
    (insertDesc_pairwise r (sortedRoots p) (sortedRoots_pairwise p)) heq

private lemma interleaves_refl_of_pos_lc {p : ℝ[X]} (hr : RealRooted p)
    (hlc : p = 0 ∨ 0 < p.leadingCoeff) : Interleaves p p := by
  rcases hlc with rfl | hpos
  · exact ⟨hr, hr, Or.inl rfl⟩
  exact ⟨hr, hr, Or.inr (Or.inr ⟨hpos, hpos, listInterleaves_refl _ (sortedRoots_pairwise p)⟩)⟩

private lemma interleaves_refl_of_nonneg {p : ℝ[X]} (hn : Nonnegative p) (hr : RealRooted p) :
    Interleaves p p :=
  interleaves_refl_of_pos_lc hr (if h : p = 0 then Or.inl h else Or.inr (nonneg_lc_pos hn h))

private lemma interleaves_mul_left {h p q : ℝ[X]} (hh : RealRooted h)
    (hlch : h = 0 ∨ 0 < h.leadingCoeff) (hpq : Interleaves p q) :
    Interleaves (h * p) (h * q) := by
  obtain ⟨hrp, hrq, hcase⟩ := hpq
  refine ⟨realRooted_mul hh hrp, realRooted_mul hh hrq, ?_⟩
  rcases hlch with rfl | hlc_h
  · left; simp
  rcases hcase with rfl | rfl | ⟨hlcp, hlcq, hlist⟩
  · left; simp
  · right; left; simp
  have hp0 : p ≠ 0 := by intro h0; subst h0; simp at hlcp
  have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hlcq
  right; right
  refine ⟨by rw [leadingCoeff_mul]; exact mul_pos hlc_h hlcp,
          by rw [leadingCoeff_mul]; exact mul_pos hlc_h hlcq, ?_⟩
  have hstep : ∀ (l : List ℝ), ∀ (a b : ℝ[X]), RealRooted a → RealRooted b → a ≠ 0 → b ≠ 0 →
      ListInterleaves (sortedRoots a) (sortedRoots b) →
      ListInterleaves (sortedRoots ((l.map fun r => X - C r).prod * a))
        (sortedRoots ((l.map fun r => X - C r).prod * b)) := by
    intro l
    induction l with
    | nil => intro a b _ _ _ _ h; simpa using h
    | cons r t ih =>
      intro a b hra hrb ha0 hb0 h
      have hrt0 : (t.map fun r => X - C r).prod ≠ 0 :=
        List.prod_ne_zero fun hm => by
          rw [List.mem_map] at hm; obtain ⟨x, _, hx⟩ := hm; exact X_sub_C_ne_zero x hx
      have hrr : RealRooted (t.map fun r => X - C r).prod :=
        realRooted_list_prod fun x hx => by
          rw [List.mem_map] at hx; obtain ⟨c, _, rfl⟩ := hx; exact realRooted_X_sub_C c
      have heqa : ((r :: t).map fun r => X - C r).prod * a =
          (X - C r) * ((t.map fun r => X - C r).prod * a) := by simp [mul_assoc]
      have heqb : ((r :: t).map fun r => X - C r).prod * b =
          (X - C r) * ((t.map fun r => X - C r).prod * b) := by simp [mul_assoc]
      rw [heqa, heqb,
          sortedRoots_mul_eq_insertDesc (realRooted_mul hrr hra) (mul_ne_zero hrt0 ha0),
          sortedRoots_mul_eq_insertDesc (realRooted_mul hrr hrb) (mul_ne_zero hrt0 hb0)]
      exact listInterleaves_insertDesc r (sortedRoots_pairwise _) (sortedRoots_pairwise _)
        (ih a b hra hrb ha0 hb0 h)
  have heqh := realRooted_eq_prod_sortedRoots hh
  have hcp : sortedRoots (h * p) = sortedRoots (((sortedRoots h).map fun r => X - C r).prod * p) := by
    conv_lhs => rw [heqh, mul_assoc]
    unfold sortedRoots; rw [roots_C_mul _ (ne_of_gt hlc_h)]
  have hcq : sortedRoots (h * q) = sortedRoots (((sortedRoots h).map fun r => X - C r).prod * q) := by
    conv_lhs => rw [heqh, mul_assoc]
    unfold sortedRoots; rw [roots_C_mul _ (ne_of_gt hlc_h)]
  rw [hcp, hcq]
  exact hstep (sortedRoots h) p q hrp hrq hp0 hq0 hlist

private lemma interleaves_mul_right {h p q : ℝ[X]} (hh : RealRooted h)
    (hlch : h = 0 ∨ 0 < h.leadingCoeff) (hpq : Interleaves p q) :
    Interleaves (p * h) (q * h) := by
  simpa [mul_comm] using interleaves_mul_left hh hlch hpq

private lemma interleaves_X_swap {f g : ℝ[X]} (hnf : Nonnegative f) (hng : Nonnegative g)
    (hfg : Interleaves f g) : Interleaves g (X * f) := by
  obtain ⟨hrf, hrg, hcase⟩ := hfg
  refine ⟨hrg, realRooted_mul realRooted_X hrf, ?_⟩
  rcases hcase with rfl | rfl | ⟨hlcf, hlcg, hlen1, hlen2, hle1, hle2⟩
  · right; left; simp
  · left; rfl
  have hf0 : f ≠ 0 := by intro h0; subst h0; simp at hlcf
  have hg0 : g ≠ 0 := by intro h0; subst h0; simp at hlcg
  right; right
  refine ⟨hlcg, by rw [leadingCoeff_mul, leadingCoeff_X, one_mul]; exact hlcf, ?_⟩
  have hXf : sortedRoots (X * f) = 0 :: sortedRoots f := by
    have heq : X * f = (X - C 0) * f := by simp
    rw [heq, sortedRoots_mul_eq_insertDesc hrf hf0 0]
    have hall : ∀ b ∈ sortedRoots f, b ≤ 0 := fun b hb =>
      nonneg_root_nonpos hnf hf0 ((mem_roots hf0).mp (by rw [← sortedRoots_coe]; exact Multiset.mem_coe.mpr hb))
    cases hsf : sortedRoots f with
    | nil => simp [insertDesc]
    | cons a t => simp only [insertDesc]; rw [if_pos (hall a (by simp [hsf]))]
  rw [hXf]
  refine ⟨by simp; omega, by simp; omega, fun k hkβ hkα => ?_, fun k hkβ hkα => ?_⟩
  · cases k with
    | zero =>
      simp only [List.getElem_cons_zero]
      exact nonneg_root_nonpos hng hg0 ((mem_roots hg0).mp (by rw [← sortedRoots_coe]; exact Multiset.mem_coe.mpr (List.getElem_mem hkβ)))
    | succ k =>
      simp only [List.getElem_cons_succ]
      exact hle2 k (by simp at hkα; omega) (by omega)
  · simp only [List.getElem_cons_succ]
    exact hle1 k (by simp at hkα; omega) (by omega)

private lemma interleaves_div_common {p q : ℝ[X]} {r : ℝ}
    (hpq : Interleaves p q) (hrp : p.eval r = 0) (hrq : q.eval r = 0)
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) :
    Interleaves (p /ₘ (X - C r)) (q /ₘ (X - C r)) := by
  obtain ⟨hr_p, hr_q, hcase⟩ := hpq
  rcases hcase with h | h | ⟨hlcp, hlcq, hlist⟩
  · exact absurd h hp0
  · exact absurd h hq0
  have hp_eq : (X - C r) * (p /ₘ (X - C r)) = p := mul_divByMonic_eq_iff_isRoot.mpr hrp
  have hq_eq : (X - C r) * (q /ₘ (X - C r)) = q := mul_divByMonic_eq_iff_isRoot.mpr hrq
  set p' := p /ₘ (X - C r)
  set q' := q /ₘ (X - C r)
  have hrp' : RealRooted p' := realRooted_of_dvd hr_p hp0 ⟨X - C r, by rw [mul_comm, hp_eq]⟩
  have hrq' : RealRooted q' := realRooted_of_dvd hr_q hq0 ⟨X - C r, by rw [mul_comm, hq_eq]⟩
  have hlcp' : 0 < p'.leadingCoeff := by
    have := congrArg leadingCoeff hp_eq
    rw [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] at this; linarith
  have hlcq' : 0 < q'.leadingCoeff := by
    have := congrArg leadingCoeff hq_eq
    rw [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] at this; linarith
  have hrmp : r ∈ sortedRoots p := by
    rw [← Multiset.mem_coe, sortedRoots_coe]; exact (mem_roots hp0).mpr hrp
  have hrmq : r ∈ sortedRoots q := by
    rw [← Multiset.mem_coe, sortedRoots_coe]; exact (mem_roots hq0).mpr hrq
  have hsp' : sortedRoots p' = (sortedRoots p).erase r := by
    have hmul : p.roots = r ::ₘ p'.roots := by
      rw [← hp_eq, roots_mul (hp_eq ▸ hp0), roots_X_sub_C]; simp
    have hperm : (sortedRoots p' : Multiset ℝ) = (((sortedRoots p).erase r : List ℝ) : Multiset ℝ) := by
      rw [sortedRoots_coe, ← Multiset.coe_erase, sortedRoots_coe, hmul, Multiset.erase_cons_head]
    exact List.Perm.eq_of_pairwise' (sortedRoots_pairwise p') (list_erase_pairwise r (sortedRoots_pairwise p))
      (Multiset.coe_eq_coe.mp hperm)
  have hsq' : sortedRoots q' = (sortedRoots q).erase r := by
    have hmul : q.roots = r ::ₘ q'.roots := by
      rw [← hq_eq, roots_mul (hq_eq ▸ hq0), roots_X_sub_C]; simp
    have hperm : (sortedRoots q' : Multiset ℝ) = (((sortedRoots q).erase r : List ℝ) : Multiset ℝ) := by
      rw [sortedRoots_coe, ← Multiset.coe_erase, sortedRoots_coe, hmul, Multiset.erase_cons_head]
    exact List.Perm.eq_of_pairwise' (sortedRoots_pairwise q') (list_erase_pairwise r (sortedRoots_pairwise q))
      (Multiset.coe_eq_coe.mp hperm)
  refine ⟨hrp', hrq', Or.inr (Or.inr ⟨hlcp', hlcq', ?_⟩)⟩
  rw [hsp', hsq']
  exact listInterleaves_erase r (sortedRoots_pairwise p) (sortedRoots_pairwise q) hrmp hrmq hlist

/-! ### Part 4: Chudnovsky-Seymour theorem (arXiv:1410.6601, Theorem 7.8) -/

private lemma cs_common_interleaver (fs : List ℝ[X]) (hne : fs ≠ [])
    (hnz : ∀ f ∈ fs, f ≠ 0) (hrr : ∀ f ∈ fs, RealRooted f)
    (hlc : ∀ f ∈ fs, 0 < f.leadingCoeff)
    (hpair : ∀ f ∈ fs, ∀ g ∈ fs, ∃ h : ℝ[X], h ≠ 0 ∧ Interleaves h f ∧ Interleaves h g) :
    ∃ H : ℝ[X], H ≠ 0 ∧ RealRooted H ∧ 0 < H.leadingCoeff ∧
      ∀ f ∈ fs, Interleaves H f := by
  have hmin : ∃ f0 ∈ fs, ∀ f ∈ fs, f0.natDegree ≤ f.natDegree := by
    induction fs with
    | nil => exact absurd rfl hne
    | cons a t ih =>
      by_cases ht : t = []
      · subst ht; exact ⟨a, by simp, fun f hf => by simp at hf; subst hf; exact le_rfl⟩
      · obtain ⟨m, hm, hmle⟩ := ih ht (fun f hf => hnz f (by simp [hf]))
          (fun f hf => hrr f (by simp [hf])) (fun f hf => hlc f (by simp [hf]))
          (fun f hf g hg => hpair f (by simp [hf]) g (by simp [hg]))
        by_cases h : a.natDegree ≤ m.natDegree
        · exact ⟨a, by simp, fun f hf => by
            rcases List.mem_cons.mp hf with rfl | hft
            · exact le_rfl
            · exact le_trans h (hmle f hft)⟩
        · exact ⟨m, by simp [hm], fun f hf => by
            rcases List.mem_cons.mp hf with rfl | hft
            · omega
            · exact hmle f hft⟩
  obtain ⟨f0, hf0, hmin_deg⟩ := hmin
  set e := f0.natDegree with he_def
  have hdeg_le : ∀ f ∈ fs, e ≤ f.natDegree ∧ f.natDegree ≤ e + 1 := by
    intro f hf
    obtain ⟨h, hh0, hhf0, hhf⟩ := hpair f0 hf0 f hf
    have hrh : RealRooted h := hhf0.1
    obtain ⟨_, _, hcf0⟩ := hhf0
    obtain ⟨_, _, hcf⟩ := hhf
    rcases hcf0 with h0 | h0 | ⟨_, _, hl1, hl2, _, _⟩
    · exact absurd h0 hh0
    · exact absurd h0 (hnz f0 hf0)
    rcases hcf with h0 | h0 | ⟨_, _, hl3, hl4, _, _⟩
    · exact absurd h0 hh0
    · exact absurd h0 (hnz f hf)
    rw [sortedRoots_length hrh hh0, sortedRoots_length (hrr f0 hf0) (hnz f0 hf0)] at hl1 hl2
    rw [sortedRoots_length hrh hh0, sortedRoots_length (hrr f hf) (hnz f hf)] at hl3 hl4
    exact ⟨hmin_deg f hf, by omega⟩
  have hcross : ∀ (f g : ℝ[X]) (hf : f ∈ fs) (hg : g ∈ fs) (k : ℕ)
      (h1 : k + 1 < (sortedRoots f).length) (h2 : k < (sortedRoots g).length),
      (sortedRoots f)[k + 1] ≤ (sortedRoots g)[k] := by
    intro f g hf hg k h1 h2
    obtain ⟨h, hh0, hhf, hhg⟩ := hpair f hf g hg
    obtain ⟨hrh, _, hcf⟩ := hhf
    obtain ⟨_, _, hcg⟩ := hhg
    rcases hcf with h0 | h0 | ⟨_, _, hl1, hl2, _, hf2⟩
    · exact absurd h0 hh0
    · exact absurd h0 (hnz f hf)
    rcases hcg with h0 | h0 | ⟨_, _, hl3, hl4, hg1, _⟩
    · exact absurd h0 hh0
    · exact absurd h0 (hnz g hg)
    have hk_h : k < (sortedRoots h).length := by omega
    exact le_trans (hf2 k hk_h h1) (hg1 k hk_h h2)
  have hlen_ge : ∀ f ∈ fs, e ≤ (sortedRoots f).length := fun f hf => by
    rw [sortedRoots_length (hrr f hf) (hnz f hf)]; exact (hdeg_le f hf).1
  let γ_fn : Fin e → ℝ := fun k =>
    let vals := fs.attach.map fun ⟨f, hf⟩ => (sortedRoots f)[k.1]'(lt_of_lt_of_le k.2 (hlen_ge f hf))
    vals.toFinset.min' (by
      refine ⟨(sortedRoots f0)[k.1]'(lt_of_lt_of_le k.2 (hlen_ge f0 hf0)), ?_⟩
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨⟨f0, hf0⟩, List.mem_attach _ _, rfl⟩)
  have hγ_le : ∀ (k : Fin e) (f : ℝ[X]) (hf : f ∈ fs),
      γ_fn k ≤ (sortedRoots f)[k.1]'(lt_of_lt_of_le k.2 (hlen_ge f hf)) := by
    intro k f hf
    refine Finset.min'_le _ _ ?_
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨⟨f, hf⟩, List.mem_attach _ _, rfl⟩
  have hγ_mem : ∀ (k : Fin e), ∃ (f : ℝ[X]) (hf : f ∈ fs),
      γ_fn k = (sortedRoots f)[k.1]'(lt_of_lt_of_le k.2 (hlen_ge f hf)) := by
    intro k
    let vals := fs.attach.map fun ⟨f, hf⟩ => (sortedRoots f)[k.1]'(lt_of_lt_of_le k.2 (hlen_ge f hf))
    have hne_v : vals.toFinset.Nonempty := ⟨(sortedRoots f0)[k.1]'(lt_of_lt_of_le k.2 (hlen_ge f0 hf0)), by
      rw [List.mem_toFinset, List.mem_map]; exact ⟨⟨f0, hf0⟩, List.mem_attach _ _, rfl⟩⟩
    have hm := Finset.min'_mem vals.toFinset hne_v
    rw [List.mem_toFinset, List.mem_map] at hm
    obtain ⟨⟨f, hf⟩, _, heq⟩ := hm
    exact ⟨f, hf, heq.symm⟩
  let γ : List ℝ := List.ofFn γ_fn
  have hγ_sorted : γ.Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [γ, List.length_ofFn] at hi hj
    simp only [γ, List.getElem_ofFn]
    obtain ⟨g, hg, hgeq⟩ := hγ_mem ⟨i, hi⟩
    rw [hgeq]
    exact le_trans (hγ_le ⟨j, hj⟩ g hg)
      ((List.pairwise_iff_getElem.mp (sortedRoots_pairwise g)) i j
        (by rw [sortedRoots_length (hrr g hg) (hnz g hg)]; have := hdeg_le g hg; omega)
        (by rw [sortedRoots_length (hrr g hg) (hnz g hg)]; have := hdeg_le g hg; omega) hij)
  let H : ℝ[X] := (γ.map fun r => X - C r).prod
  have hH0 : H ≠ 0 := List.prod_ne_zero fun hm => by
    rw [List.mem_map] at hm; obtain ⟨r, _, hr⟩ := hm; exact X_sub_C_ne_zero r hr
  have hHrr : RealRooted H := realRooted_list_prod fun p hp => by
    rw [List.mem_map] at hp; obtain ⟨r, _, rfl⟩ := hp; exact realRooted_X_sub_C r
  have hHlc : H.leadingCoeff = 1 := by
    have : ∀ l : List ℝ, (l.map fun r => X - C r).prod.Monic := fun l => by
      induction l with
      | nil => exact monic_one
      | cons a t ih => exact (monic_X_sub_C a).mul ih
    exact (this γ).leadingCoeff
  have hHsr : sortedRoots H = γ :=
    sortedRoots_eq_of_eq_prod one_ne_zero hγ_sorted (by simp [H])
  refine ⟨H, hH0, hHrr, by rw [hHlc]; exact zero_lt_one, fun f hf => ?_⟩
  refine ⟨hHrr, hrr f hf, Or.inr (Or.inr ⟨by rw [hHlc]; exact zero_lt_one, hlc f hf, ?_⟩)⟩
  rw [hHsr]
  have hfl := sortedRoots_length (hrr f hf) (hnz f hf)
  have hfd := hdeg_le f hf
  refine ⟨by simp [γ]; omega, by simp [γ]; omega, fun k hkγ hkf => ?_, fun k hkγ hkf => ?_⟩
  · simp only [γ, List.length_ofFn] at hkγ
    simp only [γ, List.getElem_ofFn]
    exact hγ_le ⟨k, hkγ⟩ f hf
  · simp only [γ, List.length_ofFn] at hkγ
    simp only [γ, List.getElem_ofFn]
    obtain ⟨g, hg, hgeq⟩ := hγ_mem ⟨k, hkγ⟩
    rw [hgeq]
    exact hcross f g hf hg k hkf (by rw [sortedRoots_length (hrr g hg) (hnz g hg)]; have := hdeg_le g hg; omega)

private lemma eval_sign_of_interleaves {H f : ℝ[X]} (hH0 : H ≠ 0) (hf0 : f ≠ 0)
    (hHlc : 0 < H.leadingCoeff) (hflc : 0 < f.leadingCoeff)
    (hHf : Interleaves H f) {k : ℕ} (hk : k < (sortedRoots H).length) :
    0 ≤ (-1 : ℝ) ^ (k + 1) * f.eval (sortedRoots H)[k] := by
  obtain ⟨_, hfrr, hcase⟩ := hHf
  rcases hcase with h | h | ⟨_, _, hlen1, hlen2, hle1, hle2⟩
  · exact absurd h hH0
  · exact absurd h hf0
  rw [realRooted_eval_eq_prod_sortedRoots hfrr]
  set α := (sortedRoots H)[k]
  set β := sortedRoots f
  have hβs := sortedRoots_pairwise f
  have hprod_sign : ∀ (t : List ℝ) (m : ℕ),
      (∀ (i : ℕ) (hi : i < t.length), i < m → α ≤ t[i]'hi) →
      (∀ (i : ℕ) (hi : i < t.length), m ≤ i → t[i]'hi ≤ α) →
      m ≤ t.length →
      0 ≤ (-1 : ℝ) ^ m * (t.map fun r => α - r).prod := by
    intro t
    induction t with
    | nil =>
      intro m _ _ hm; simp only [List.length_nil] at hm; have : m = 0 := by omega
      subst this; simp
    | cons a s ih =>
      intro m hge hle hm
      simp only [List.map_cons, List.prod_cons]
      cases m with
      | zero =>
        have ha : 0 ≤ α - a := sub_nonneg.mpr (hle 0 (Nat.zero_lt_succ _) le_rfl)
        have hs := ih 0 (fun _ _ h => by omega)
          (fun i hi _ => hle (i + 1) (by simp at hi ⊢; omega) (Nat.zero_le _)) (Nat.zero_le _)
        simp only [pow_zero, one_mul] at hs ⊢
        exact mul_nonneg ha hs
      | succ m =>
        have ha : 0 ≤ -(α - a) := by
          have h0 : α ≤ a := hge 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          linarith
        have hs := ih m
          (fun i hi him => hge (i + 1) (by simp at hi ⊢; omega) (Nat.succ_lt_succ him))
          (fun i hi him => hle (i + 1) (by simp at hi ⊢; omega) (Nat.succ_le_succ him))
          (by simp at hm; omega)
        have heq : (-1 : ℝ) ^ (m + 1) * ((α - a) * (s.map fun r => α - r).prod) =
            -(α - a) * ((-1 : ℝ) ^ m * (s.map fun r => α - r).prod) := by ring
        rw [heq]; exact mul_nonneg ha hs
  have h1 := hprod_sign β (k + 1)
    (fun i hi hik => by
      have hkβ : k < β.length := by omega
      rcases eq_or_lt_of_le (show i ≤ k by omega) with hik_eq | hlt
      · subst hik_eq; exact hle1 i hk hi
      · exact le_trans (hle1 k hk hkβ)
          ((List.pairwise_iff_getElem.mp hβs) i k hi (by change k < β.length; exact hkβ) hlt))
    (fun i hi hik => by
      have hk1β : k + 1 < β.length := by omega
      rcases eq_or_lt_of_le hik with hik_eq | hlt
      · subst hik_eq; exact hle2 k hk hi
      · exact le_trans ((List.pairwise_iff_getElem.mp hβs) (k + 1) i (by change k + 1 < β.length; exact hk1β) hi hlt)
          (hle2 k hk hk1β))
    (by omega)
  have heq : (-1 : ℝ) ^ (k + 1) * (f.leadingCoeff * (β.map fun r => α - r).prod) =
      f.leadingCoeff * ((-1 : ℝ) ^ (k + 1) * (β.map fun r => α - r).prod) := by ring
  rw [heq]; exact mul_nonneg hflc.le h1

private lemma exists_roots_of_sign_changes {F : ℝ[X]} {d : ℕ} (hd : F.natDegree = d)
    (hlc : 0 < F.leadingCoeff)
    (pts : Fin (d + 1) → ℝ) (hinc : ∀ i j : Fin (d + 1), i < j → pts i < pts j)
    (hsign : ∀ i : Fin (d + 1), 0 < (-1 : ℝ) ^ (d - i.1) * F.eval (pts i)) :
    RealRooted F ∧
      ∃ r : Fin d → ℝ,
        (∀ k : Fin d, pts ⟨k.1, by omega⟩ < r k ∧ r k < pts ⟨k.1 + 1, by omega⟩) ∧
        sortedRoots F = List.ofFn (fun k : Fin d => r ⟨d - 1 - k.1, by omega⟩) := by
  have hF0 : F ≠ 0 := leadingCoeff_ne_zero.mp (ne_of_gt hlc)
  have hroots : ∀ k : Fin d, ∃ r ∈ Set.Ioo (pts ⟨k.1, by omega⟩) (pts ⟨k.1 + 1, by omega⟩),
      F.eval r = 0 := by
    intro k
    have hlt : pts ⟨k.1, by omega⟩ < pts ⟨k.1 + 1, by omega⟩ :=
      hinc ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (by show k.1 < k.1 + 1; omega)
    have hs1 := hsign ⟨k.1, by omega⟩
    have hs2 := hsign ⟨k.1 + 1, by omega⟩
    have hpow : (-1 : ℝ) ^ (d - k.1) = -((-1 : ℝ) ^ (d - (k.1 + 1))) := by
      have : d - k.1 = (d - (k.1 + 1)) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [hpow] at hs1
    by_cases he : Even (d - (k.1 + 1))
    · rw [he.neg_one_pow] at hs1 hs2
      simp only [one_mul, neg_mul] at hs1 hs2
      have h0 : (0 : ℝ) ∈ Set.Ioo (F.eval (pts ⟨k.1, by omega⟩)) (F.eval (pts ⟨k.1 + 1, by omega⟩)) :=
        ⟨by linarith, by linarith⟩
      obtain ⟨r, hr, hfr⟩ := intermediate_value_Ioo hlt.le F.continuous.continuousOn h0
      exact ⟨r, hr, hfr⟩
    · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow] at hs1 hs2
      simp only [neg_mul, one_mul, neg_neg] at hs1 hs2
      have h0 : (0 : ℝ) ∈ Set.Ioo (F.eval (pts ⟨k.1 + 1, by omega⟩)) (F.eval (pts ⟨k.1, by omega⟩)) :=
        ⟨by linarith, by linarith⟩
      obtain ⟨r, hr, hfr⟩ := intermediate_value_Ioo' hlt.le F.continuous.continuousOn h0
      exact ⟨r, hr, hfr⟩
  choose r hr_mem hr_eval using hroots
  have hr_inc : ∀ i j : Fin d, i < j → r i < r j := by
    intro i j hij
    have h3 : pts ⟨i.1 + 1, by omega⟩ ≤ pts ⟨j.1, by omega⟩ := by
      rcases eq_or_lt_of_le (show i.1 + 1 ≤ j.1 by omega) with he | hl
      · exact le_of_eq (congrArg pts (Fin.ext he))
      · exact le_of_lt (hinc ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩ hl)
    linarith [(hr_mem i).2, (hr_mem j).1]
  have hrinj : Function.Injective r := fun i j hij => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hij (ne_of_lt (hr_inc i j hlt))
    · exact absurd hij (ne_of_gt (hr_inc j i hgt))
  have hsub : (Finset.univ.image r).val ≤ F.roots := by
    rw [Multiset.le_iff_subset (Finset.nodup _)]
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨k, _, rfl⟩ := hx
    exact (mem_roots hF0).mpr (hr_eval k)
  have hcard_ge : d ≤ F.roots.card := by
    calc d = Fintype.card (Fin d) := by simp
      _ = (Finset.univ.image r).card := by rw [Finset.card_image_of_injective _ hrinj, Finset.card_univ]
      _ ≤ F.roots.card := Multiset.card_le_card hsub
  have hcard_eq : F.roots.card = F.natDegree := le_antisymm (card_roots' F) (hd ▸ hcard_ge)
  have hrr : RealRooted F := realRooted_iff_splits.mpr (Or.inr (splits_iff_card_roots.mpr hcard_eq))
  have hroots_eq : F.roots = (Finset.univ.image r).val := by
    symm
    refine Multiset.eq_of_le_of_card_le hsub ?_
    rw [hcard_eq, hd, Finset.card_val, Finset.card_image_of_injective _ hrinj, Finset.card_univ, Fintype.card_fin]
  let l : List ℝ := List.ofFn (fun k : Fin d => r ⟨d - 1 - k.1, by omega⟩)
  have hl_sorted : l.Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [l, List.length_ofFn] at hi hj
    simp only [l, List.getElem_ofFn]
    exact le_of_lt (hr_inc ⟨d - 1 - j, by omega⟩ ⟨d - 1 - i, by omega⟩ (by show d - 1 - j < d - 1 - i; omega))
  have hsr : sortedRoots F = l := by
    have hperm : (sortedRoots F : Multiset ℝ) = (l : Multiset ℝ) := by
      rw [sortedRoots_coe, hroots_eq]
      have hl_nodup : l.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro i j hij
        simp only [l, List.getElem_ofFn] at hij
        have := congrArg Fin.val (hrinj hij)
        have hi_l : i.1 < d := by simpa [l] using i.2
        have hj_l : j.1 < d := by simpa [l] using j.2
        dsimp only at this; exact Fin.ext (by omega)
      have hsub' : (l : Multiset ℝ) ≤ (Finset.univ.image r).val := by
        rw [Multiset.le_iff_subset (by simpa using hl_nodup)]
        intro x hx
        rw [Multiset.mem_coe, List.mem_ofFn] at hx
        obtain ⟨k, rfl⟩ := hx
        exact Finset.mem_val.mpr (Finset.mem_image_of_mem r (Finset.mem_univ _))
      symm; refine Multiset.eq_of_le_of_card_le hsub' ?_
      rw [Finset.card_val, Finset.card_image_of_injective _ hrinj, Finset.card_univ, Fintype.card_fin]
      simp [l]
    exact List.Perm.eq_of_pairwise' (sortedRoots_pairwise F) hl_sorted (Multiset.coe_eq_coe.mp hperm)
  exact ⟨hrr, r, hr_mem, hsr⟩

private lemma exists_large_pos_eval (F : ℝ[X]) (hlc : 0 < F.leadingCoeff) (B : ℝ) :
    ∃ M : ℝ, B < M ∧ 0 < F.eval M := by
  set d := F.natDegree
  set Csum := ∑ j ∈ Finset.range d, |F.coeff j|
  set M := max (max B 1) (Csum / F.leadingCoeff + 1) + 1
  have hM1 : 1 < M := by have := le_max_right B 1; have := le_max_left (max B 1) (Csum / F.leadingCoeff + 1); linarith
  have hMB : B < M := by have := le_max_left B 1; have := le_max_left (max B 1) (Csum / F.leadingCoeff + 1); linarith
  have hMC : Csum / F.leadingCoeff < M := by
    have := le_max_right (max B 1) (Csum / F.leadingCoeff + 1); linarith
  refine ⟨M, hMB, ?_⟩
  rw [eval_eq_sum_range, show F.natDegree = d from rfl, Finset.sum_range_succ]
  cases hd : d with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one]
    rw [show F.coeff 0 = F.leadingCoeff by rw [leadingCoeff, show F.natDegree = 0 from hd]]
    exact hlc
  | succ k =>
    have hd' : F.natDegree = k + 1 := hd
    have hMpos : 0 < M := by linarith
    have hdom : |∑ j ∈ Finset.range (k + 1), F.coeff j * M ^ j| ≤ Csum * M ^ k := by
      calc |∑ j ∈ Finset.range (k + 1), F.coeff j * M ^ j|
          ≤ ∑ j ∈ Finset.range (k + 1), |F.coeff j * M ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range (k + 1), |F.coeff j| * M ^ j :=
            Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_pos (pow_pos hMpos j)]
        _ ≤ ∑ j ∈ Finset.range (k + 1), |F.coeff j| * M ^ k :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hM1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (abs_nonneg _)
        _ = Csum * M ^ k := by rw [← Finset.sum_mul]; simp only [Csum, d, hd']
    have hlt : Csum < M * F.leadingCoeff := (div_lt_iff₀ hlc).mp hMC
    have hpos : 0 < M ^ k := pow_pos (by linarith) k
    have hbound : Csum * M ^ k < F.leadingCoeff * M ^ (k + 1) := by
      rw [show M ^ (k + 1) = M * M ^ k by ring]; nlinarith
    rw [show F.coeff (k + 1) = F.leadingCoeff by rw [leadingCoeff, hd']]
    linarith [(abs_le.mp hdom).1]

private lemma exists_large_neg_eval (F : ℝ[X]) (hF0 : F ≠ 0) (hlc : 0 < F.leadingCoeff) (B : ℝ) :
    ∃ L : ℝ, L < B ∧ 0 < (-1 : ℝ) ^ F.natDegree * F.eval L := by
  let G : ℝ[X] := C ((-1 : ℝ) ^ F.natDegree) * F.comp (-X)
  have hG_eval : ∀ x : ℝ, G.eval x = (-1 : ℝ) ^ F.natDegree * F.eval (-x) := fun x => by
    simp [G, eval_comp]
  have hG_lc : G.leadingCoeff = F.leadingCoeff := by
    have hneg : ∀ (p : ℝ[X]) (n : ℕ), (p.comp (-X)).coeff n = (-1 : ℝ) ^ n * p.coeff n := by
      intro p n
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [add_comp, hp, hq]; ring
      | monomial k a =>
        simp only [monomial_comp, coeff_C_mul]
        have hnp : ((-X : ℝ[X]) ^ k) = C ((-1 : ℝ) ^ k) * X ^ k := by
          rw [show (-X : ℝ[X]) = C (-1) * X by simp, mul_pow, ← map_pow]
        rw [hnp, coeff_C_mul, coeff_X_pow, coeff_monomial]
        by_cases h : k = n
        · subst h; simp [mul_comm]
        · simp [h, Ne.symm h]
    have hdeg : (F.comp (-X)).natDegree = F.natDegree := by
      rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
    rw [show G = C ((-1 : ℝ) ^ F.natDegree) * F.comp (-X) from rfl,
        leadingCoeff_C_mul', leadingCoeff, hdeg, hneg, leadingCoeff, ← mul_assoc, ← mul_pow]
    simp
  obtain ⟨M, hMB, hMpos⟩ := exists_large_pos_eval G (hG_lc ▸ hlc) (-B)
  exact ⟨-M, by linarith, by simpa [hG_eval] using hMpos⟩

private lemma cs_sum_realRooted :
    ∀ (n : ℕ) (H : ℝ[X]) (fs : List ℝ[X]),
      H.natDegree = n → H ≠ 0 → RealRooted H → 0 < H.leadingCoeff →
      fs ≠ [] → (∀ f ∈ fs, f ≠ 0) → (∀ f ∈ fs, 0 < f.leadingCoeff) →
      (∀ f ∈ fs, Interleaves H f) →
      RealRooted fs.sum ∧ 0 < fs.sum.leadingCoeff := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H fs hHn hH0 hHrr hHlc hne hnz hlc hHf
    have hsum_deg : ∃ f ∈ fs, ∀ g ∈ fs, g.natDegree ≤ f.natDegree := by
      induction fs with
      | nil => exact absurd rfl hne
      | cons a t ihf =>
        by_cases ht : t = []
        · subst ht; exact ⟨a, by simp, fun g hg => by simp at hg; subst hg; exact le_rfl⟩
        · obtain ⟨m, hm, hmge⟩ := ihf ht (fun f hf => hnz f (by simp [hf]))
            (fun f hf => hlc f (by simp [hf])) (fun f hf => hHf f (by simp [hf]))
          by_cases h : m.natDegree ≤ a.natDegree
          · exact ⟨a, by simp, fun g hg => by
              rcases List.mem_cons.mp hg with rfl | hgt
              · exact le_rfl
              · exact le_trans (hmge g hgt) h⟩
          · exact ⟨m, by simp [hm], fun g hg => by
              rcases List.mem_cons.mp hg with rfl | hgt
              · omega
              · exact hmge g hgt⟩
    obtain ⟨fmax, hfmax, hmax_ge⟩ := hsum_deg
    set d := fmax.natDegree with hd_def
    have hsum_coeff_d : 0 < fs.sum.coeff d := by
      have hsc : ∀ l : List ℝ[X], l.sum.coeff d = (l.map fun f => f.coeff d).sum := fun l => by
        induction l with
        | nil => simp
        | cons a t iht => simp [iht]
      rw [hsc]
      have hnn : ∀ f ∈ fs, 0 ≤ f.coeff d := fun f hf => by
        rcases eq_or_lt_of_le (hmax_ge f hf) with heq | hlt
        · rw [← heq, ← leadingCoeff]; exact (hlc f hf).le
        · rw [coeff_eq_zero_of_natDegree_lt hlt]
      have hpos_m : 0 < fmax.coeff d := by rw [← leadingCoeff]; exact hlc fmax hfmax
      clear hsc hne hnz hlc hHf
      induction fs with
      | nil => simp at hfmax
      | cons a t iht =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hfmax with rfl | hmt
        · have htnn : 0 ≤ (t.map fun f => f.coeff d).sum :=
            List.sum_nonneg fun x hx => by
              rw [List.mem_map] at hx; obtain ⟨f, hf, rfl⟩ := hx; exact hnn f (by simp [hf])
          linarith
        · have htn : 0 < (t.map fun f => f.coeff d).sum :=
            iht hmt (fun f hf => hmax_ge f (by simp [hf])) (fun f hf => hnn f (by simp [hf]))
          linarith [hnn a (by simp)]
    have hsum_deg_eq : fs.sum.natDegree = d := by
      refine le_antisymm ?_ (le_natDegree_of_ne_zero (ne_of_gt hsum_coeff_d))
      have : ∀ l : List ℝ[X], (∀ f ∈ l, f.natDegree ≤ d) → l.sum.natDegree ≤ d := fun l hl => by
        induction l with
        | nil => simp
        | cons a t iht =>
          simp only [List.sum_cons]
          exact le_trans (natDegree_add_le _ _) (max_le (hl a (by simp)) (iht fun f hf => hl f (by simp [hf])))
      exact this fs hmax_ge
    have hsum_lc : 0 < fs.sum.leadingCoeff := by rwa [leadingCoeff, hsum_deg_eq]
    have hsum_ne : fs.sum ≠ 0 := leadingCoeff_ne_zero.mp (ne_of_gt hsum_lc)
    refine ⟨?_, hsum_lc⟩
    set α := sortedRoots H
    have hαlen : α.length = n := by rw [sortedRoots_length hHrr hH0, hHn]
    have hαs := sortedRoots_pairwise H
    have hd_bounds : n ≤ d ∧ d ≤ n + 1 := by
      obtain ⟨_, hfrr, hcase⟩ := hHf fmax hfmax
      rcases hcase with h | h | ⟨_, _, hl1, hl2, _, _⟩
      · exact absurd h hH0
      · exact absurd h (hnz fmax hfmax)
      rw [sortedRoots_length hHrr hH0, hHn, sortedRoots_length hfrr (hnz fmax hfmax)] at hl1 hl2
      exact ⟨hl1, hl2⟩
    have hdiv_step : ∀ r ∈ α, (∀ f ∈ fs, f.eval r = 0) → RealRooted fs.sum := by
      intro r hr hall
      have hHr : H.eval r = 0 :=
        (mem_roots hH0).mp (by rw [← sortedRoots_coe]; exact Multiset.mem_coe.mpr hr)
      set H' := H /ₘ (X - C r)
      have hHeq : (X - C r) * H' = H := mul_divByMonic_eq_iff_isRoot.mpr hHr
      have hH'0 : H' ≠ 0 := by intro h0; rw [h0, mul_zero] at hHeq; exact hH0 hHeq.symm
      have hH'deg : H'.natDegree < n := by
        have := congrArg natDegree hHeq
        rw [natDegree_mul (X_sub_C_ne_zero r) hH'0, natDegree_X_sub_C, hHn] at this; omega
      have hH'rr : RealRooted H' := realRooted_of_dvd hHrr hH0 ⟨X - C r, by rw [mul_comm, hHeq]⟩
      have hH'lc : 0 < H'.leadingCoeff := by
        have := congrArg leadingCoeff hHeq
        rw [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] at this; linarith
      let fs' : List ℝ[X] := fs.map fun f => f /ₘ (X - C r)
      have hfs'_ne : fs' ≠ [] := by simp [fs', hne]
      have hfs'_nz : ∀ g ∈ fs', g ≠ 0 := fun g hg => by
        rw [List.mem_map] at hg; obtain ⟨f, hf, rfl⟩ := hg
        intro h0; have heq := mul_divByMonic_eq_iff_isRoot.mpr (hall f hf)
        rw [h0, mul_zero] at heq; exact hnz f hf heq.symm
      have hfs'_lc : ∀ g ∈ fs', 0 < g.leadingCoeff := fun g hg => by
        rw [List.mem_map] at hg; obtain ⟨f, hf, rfl⟩ := hg
        have := congrArg leadingCoeff (mul_divByMonic_eq_iff_isRoot.mpr (hall f hf))
        rw [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] at this
        linarith [hlc f hf]
      have hfs'_int : ∀ g ∈ fs', Interleaves H' g := fun g hg => by
        rw [List.mem_map] at hg; obtain ⟨f, hf, rfl⟩ := hg
        exact interleaves_div_common (hHf f hf) hHr (hall f hf) hH0 (hnz f hf)
      have hrr' := (ih H'.natDegree hH'deg H' fs' rfl hH'0 hH'rr hH'lc hfs'_ne hfs'_nz hfs'_lc hfs'_int).1
      have hsum_eq_l : ∀ l : List ℝ[X], (∀ f ∈ l, f.eval r = 0) →
          l.sum = (X - C r) * (l.map fun f => f /ₘ (X - C r)).sum := fun l hl => by
        induction l with
        | nil => simp
        | cons a t iht =>
          simp only [List.map_cons, List.sum_cons, mul_add]
          rw [mul_divByMonic_eq_iff_isRoot.mpr (hl a (by simp)), iht (fun f hf => hl f (by simp [hf]))]
      have hsum_eq : fs.sum = (X - C r) * fs'.sum := hsum_eq_l fs hall
      rw [hsum_eq]; exact realRooted_mul (realRooted_X_sub_C r) hrr'
    by_cases hrep : ∃ (k : ℕ) (hk1 : k + 1 < α.length), α[k]'(by omega) = α[k + 1]
    · obtain ⟨k, hk1, heq⟩ := hrep
      apply hdiv_step α[k + 1] (List.getElem_mem hk1)
      intro f hf
      obtain ⟨_, _, hcase⟩ := hHf f hf
      rcases hcase with h | h | ⟨_, _, hl1, _, hle1, hle2⟩
      · exact absurd h hH0
      · exact absurd h (hnz f hf)
      have hβk1 : k + 1 < (sortedRoots f).length := by have hα_eq : α.length = (sortedRoots H).length := rfl; omega
      have hfeq : (sortedRoots f)[k + 1] = α[k + 1] := by
        have h1 : α[k + 1] ≤ (sortedRoots f)[k + 1] := hle1 (k + 1) hk1 hβk1
        have h2 : (sortedRoots f)[k + 1] ≤ α[k]'(by omega) := hle2 k (by rw [show α = sortedRoots H from rfl] at hk1; omega) hβk1
        linarith
      rw [← hfeq]
      exact (mem_roots (hnz f hf)).mp (by rw [← sortedRoots_coe]; exact Multiset.mem_coe.mpr (List.getElem_mem hβk1))
    have hstrict : ∀ (i j : ℕ) (hi : i < α.length) (hj : j < α.length), i < j → α[j] < α[i] := by
      intro i j hi hj hij
      have hge := (List.pairwise_iff_getElem.mp hαs) i j hi hj hij
      by_contra hnot; push Not at hnot
      have hi1 : i + 1 < α.length := by omega
      have h1 := (List.pairwise_iff_getElem.mp hαs) i (i + 1) hi hi1 (Nat.lt_succ_self i)
      have h2 : α[j] ≤ α[i + 1] := by
        rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with h | h
        · subst h; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hαs) (i + 1) j hi1 hj h
      exact hrep ⟨i, hi1, by linarith⟩
    have hterm_sign_eq : ∀ (l : List ℝ[X]) (x : ℝ) (m : ℕ),
        (-1 : ℝ) ^ m * l.sum.eval x = (l.map fun f => (-1 : ℝ) ^ m * f.eval x).sum := fun l x m => by
      induction l with
      | nil => simp
      | cons a t iht =>
        simp only [List.sum_cons, eval_add, mul_add, List.map_cons, iht]
    have hterm_sign : ∀ (k : ℕ) (hk : k < α.length),
        0 ≤ (-1 : ℝ) ^ (k + 1) * fs.sum.eval α[k] := fun k hk => by
      rw [hterm_sign_eq]
      exact List.sum_nonneg fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨f, hf, rfl⟩ := hx
        exact eval_sign_of_interleaves hH0 (hnz f hf) hHlc (hlc f hf) (hHf f hf) hk
    by_cases hzero : ∃ (k : ℕ) (hk : k < α.length), fs.sum.eval α[k] = 0
    · obtain ⟨k, hk, hzk⟩ := hzero
      apply hdiv_step α[k] (List.getElem_mem hk)
      intro f hf
      have hev : (fs.map fun g => (-1 : ℝ) ^ (k + 1) * g.eval α[k]).sum = 0 := by
        rw [← hterm_sign_eq, hzk, mul_zero]
      have hnn : ∀ x ∈ fs.map fun g => (-1 : ℝ) ^ (k + 1) * g.eval α[k], 0 ≤ x := fun x hx => by
        rw [List.mem_map] at hx; obtain ⟨g, hg, rfl⟩ := hx
        exact eval_sign_of_interleaves hH0 (hnz g hg) hHlc (hlc g hg) (hHf g hg) hk
      have hzero_f := list_sum_eq_zero_of_nonneg hnn hev _ (List.mem_map_of_mem hf)
      exact (mul_eq_zero.mp hzero_f).resolve_left (pow_ne_zero _ (by norm_num))
    have hpos_sign : ∀ (k : ℕ) (hk : k < α.length),
        0 < (-1 : ℝ) ^ (k + 1) * fs.sum.eval α[k] := fun k hk =>
      lt_of_le_of_ne (hterm_sign k hk) (Ne.symm fun h0 =>
        hzero ⟨k, hk, (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by norm_num))⟩)
    cases hn : n with
    | zero =>
      rcases eq_or_lt_of_le hd_bounds.1 with hd0 | hd1
      · rw [eq_C_of_natDegree_eq_zero (by omega : fs.sum.natDegree = 0)]; exact realRooted_C _
      · exact realRooted_of_natDegree_le_one (by omega : fs.sum.natDegree ≤ 1)
    | succ m =>
      have hαpos : 0 < α.length := by omega
      obtain ⟨M, hMgt, hMpos⟩ := exists_large_pos_eval fs.sum hsum_lc (α[0]'hαpos)
      rcases eq_or_lt_of_le hd_bounds.1 with hdeq | hdsucc
      · let pts : Fin (d + 1) → ℝ := fun i =>
          if hi : i.1 < d then α[d - 1 - i.1]'(by omega) else M
        exact (exists_roots_of_sign_changes hsum_deg_eq hsum_lc pts (fun i j hij => by
          dsimp only [pts]; split_ifs with hi hj
          · exact hstrict (d - 1 - j.1) (d - 1 - i.1) (by omega) (by omega) (by omega)
          · have h0le : α[d - 1 - i.1]'(by omega) ≤ α[0]'hαpos := by
              by_cases hz : d - 1 - i.1 = 0
              · exact le_of_eq (by congr 1)
              · exact le_of_lt (hstrict 0 (d - 1 - i.1) hαpos (by omega) (by omega))
            linarith
          · omega
          · omega) (fun i => by
          dsimp only [pts]; split_ifs with hi
          · rw [show d - i.1 = (d - 1 - i.1) + 1 by omega]; exact hpos_sign (d - 1 - i.1) (by omega)
          · rw [show d - i.1 = 0 by omega, pow_zero, one_mul]; exact hMpos)).1
      · have hdeq : d = n + 1 := by omega
        obtain ⟨L, hLlt, hLpos⟩ := exists_large_neg_eval fs.sum hsum_ne hsum_lc (α[n - 1]'(by omega))
        let pts : Fin (d + 1) → ℝ := fun i =>
          if h0 : i.1 = 0 then L
          else if hi : i.1 ≤ n then α[n - i.1]'(by omega)
          else M
        exact (exists_roots_of_sign_changes hsum_deg_eq hsum_lc pts (fun i j hij => by
          dsimp only [pts]; split_ifs with h0i h0j hii hji
          · omega
          · have hle : α[n - 1]'(by omega) ≤ α[n - j.1]'(by omega) := by
              by_cases he : j.1 = 1
              · exact le_of_eq (by congr 1; omega)
              · exact le_of_lt (hstrict (n - j.1) (n - 1) (by omega) (by omega) (by omega))
            linarith
          · have h0le : α[n - 1]'(by omega) ≤ α[0]'hαpos := by
              by_cases he : n - 1 = 0
              · exact le_of_eq (by congr 1)
              · exact le_of_lt (hstrict 0 (n - 1) hαpos (by omega) (by omega))
            linarith
          · omega
          · exact hstrict (n - j.1) (n - i.1) (by omega) (by omega) (by omega)
          · have h0le : α[n - i.1]'(by omega) ≤ α[0]'hαpos := by
              by_cases he : n - i.1 = 0
              · exact le_of_eq (by congr 1)
              · exact le_of_lt (hstrict 0 (n - i.1) hαpos (by omega) (by omega))
            linarith
          · omega
          · omega
          · omega) (fun i => by
          dsimp only [pts]; split_ifs with h0i hii
          · rw [h0i, Nat.sub_zero, ← hsum_deg_eq]; exact hLpos
          · rw [show d - i.1 = (n - i.1) + 1 by omega]; exact hpos_sign (n - i.1) (by omega)
          · rw [show d - i.1 = 0 by omega, pow_zero, one_mul]; exact hMpos)).1

private lemma cs_nonneg_sum_realRooted (fs : List ℝ[X])
    (hnz : ∀ f ∈ fs, f ≠ 0) (hrr : ∀ f ∈ fs, RealRooted f)
    (hlc : ∀ f ∈ fs, 0 < f.leadingCoeff)
    (hpair : ∀ f ∈ fs, ∀ g ∈ fs, ∃ h : ℝ[X], h ≠ 0 ∧ Interleaves h f ∧ Interleaves h g) :
    RealRooted fs.sum := by
  by_cases hne : fs = []
  · subst hne; simpa using realRooted_zero
  obtain ⟨H, hH0, hHrr, hHlc, hHf⟩ := cs_common_interleaver fs hne hnz hrr hlc hpair
  exact (cs_sum_realRooted H.natDegree H fs rfl hH0 hHrr hHlc hne hnz hlc hHf).1

/-! ### Part 5: Branden Lemma 8.3 (`pbfg`) and Lemma 8.4 (`pblm`) -/

private lemma interleaving_dot_realRooted {n : ℕ} {f g : Fin n → ℝ[X]}
    (hf : Interlacing f) (hg : Interlacing g) :
    RealRooted (∑ i : Fin n, f i * g i.rev) := by
  let raw : List (Fin n) := List.finRange n
  let filt : List (Fin n) := raw.filter fun i => decide (f i * g i.rev ≠ 0)
  have hsum_eq : (∑ i : Fin n, f i * g i.rev) = (filt.map fun i => f i * g i.rev).sum := by
    rw [fin_sum_eq_list_sum]; exact finset_filter_list_sum raw (fun i => f i * g i.rev)
  rw [hsum_eq]
  apply cs_nonneg_sum_realRooted
  · intro p hp; rw [List.mem_map] at hp; obtain ⟨i, hi, rfl⟩ := hp
    simpa [filt] using (List.mem_filter.mp hi).2
  · intro p hp; rw [List.mem_map] at hp; obtain ⟨i, _, rfl⟩ := hp
    exact realRooted_mul (hf.1 i).2 (hg.1 i.rev).2
  · intro p hp; rw [List.mem_map] at hp; obtain ⟨i, hi, rfl⟩ := hp
    have hne : f i * g i.rev ≠ 0 := by simpa [filt] using (List.mem_filter.mp hi).2
    exact nonneg_lc_pos (nonneg_mul (hf.1 i).1 (hg.1 i.rev).1) hne
  · intro p hp q hq
    rw [List.mem_map] at hp hq
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨j, hj, rfl⟩ := hq
    have hni : f i * g i.rev ≠ 0 := by simpa [filt] using (List.mem_filter.mp hi).2
    have hnj : f j * g j.rev ≠ 0 := by simpa [filt] using (List.mem_filter.mp hj).2
    have hfi0 := left_ne_zero_of_mul hni
    have hgi0 := right_ne_zero_of_mul hni
    have hfj0 := left_ne_zero_of_mul hnj
    have hgj0 := right_ne_zero_of_mul hnj
    rcases lt_trichotomy i j with hij | rfl | hji
    · refine ⟨f i * g j.rev, mul_ne_zero hfi0 hgj0,
        interleaves_mul_left (hf.1 i).2 (Or.inr (nonneg_lc_pos (hf.1 i).1 hfi0))
          (hg.2 j.rev i.rev (Fin.rev_lt_rev.mpr hij)),
        interleaves_mul_right (hg.1 j.rev).2 (Or.inr (nonneg_lc_pos (hg.1 j.rev).1 hgj0))
          (hf.2 i j hij)⟩
    · exact ⟨f i * g i.rev, hni,
        interleaves_refl_of_nonneg (nonneg_mul (hf.1 i).1 (hg.1 i.rev).1)
          (realRooted_mul (hf.1 i).2 (hg.1 i.rev).2),
        interleaves_refl_of_nonneg (nonneg_mul (hf.1 i).1 (hg.1 i.rev).1)
          (realRooted_mul (hf.1 i).2 (hg.1 i.rev).2)⟩
    · refine ⟨f j * g i.rev, mul_ne_zero hfj0 hgi0,
        interleaves_mul_right (hg.1 i.rev).2 (Or.inr (nonneg_lc_pos (hg.1 i.rev).1 hgi0))
          (hf.2 j i hji),
        interleaves_mul_left (hf.1 j).2 (Or.inr (nonneg_lc_pos (hf.1 j).1 hfj0))
          (hg.2 i.rev j.rev (Fin.rev_lt_rev.mpr hji))⟩

private lemma interleaves_imp_linear_realRooted {f g : ℝ[X]}
    (hnf : Nonnegative f) (hng : Nonnegative g) (hfg : Interleaves f g)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RealRooted ((C a * X + C b) * f + g) := by
  obtain ⟨hrf, hrg, hcase⟩ := hfg
  rcases hcase with rfl | rfl | ⟨hlcf, hlcg, hlist⟩
  · simpa using hrg
  · simpa using realRooted_mul (realRooted_linear a b) hrf
  have hfg' : Interleaves f g := ⟨hrf, hrg, Or.inr (Or.inr ⟨hlcf, hlcg, hlist⟩)⟩
  have hgf : Interleaves g (X * f) := interleaves_X_swap hnf hng hfg'
  have hf0 : f ≠ 0 := leadingCoeff_ne_zero.mp (ne_of_gt hlcf)
  have hg0 : g ≠ 0 := leadingCoeff_ne_zero.mp (ne_of_gt hlcg)
  have hff : Interleaves f (X * f) := by
    refine ⟨hrf, realRooted_mul realRooted_X hrf, Or.inr (Or.inr ⟨hlcf,
      by rw [leadingCoeff_mul, leadingCoeff_X, one_mul]; exact hlcf, ?_⟩)⟩
    have hXf : sortedRoots (X * f) = 0 :: sortedRoots f := by
      have heq : X * f = (X - C 0) * f := by simp
      rw [heq, sortedRoots_mul_eq_insertDesc hrf hf0 0]
      have hall : ∀ c ∈ sortedRoots f, c ≤ 0 := fun c hc =>
        nonneg_root_nonpos hnf hf0 ((mem_roots hf0).mp (by rw [← sortedRoots_coe]; exact Multiset.mem_coe.mpr hc))
      cases hsf : sortedRoots f with
      | nil => simp [insertDesc]
      | cons c t => simp only [insertDesc]; rw [if_pos (hall c (by simp [hsf]))]
    rw [hXf]
    refine ⟨by simp, by simp, fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
    · cases k with
      | zero =>
        simp only [List.getElem_cons_zero]
        exact nonneg_root_nonpos hnf hf0 ((mem_roots hf0).mp (by rw [← sortedRoots_coe]; exact Multiset.mem_coe.mpr (List.getElem_mem hk1)))
      | succ k =>
        simp only [List.getElem_cons_succ]
        exact (List.pairwise_iff_getElem.mp (sortedRoots_pairwise f)) k (k + 1) (by omega) hk1 (Nat.lt_succ_self k)
    · simp only [List.getElem_cons_succ]; exact le_rfl
  have hscale : ∀ (c : ℝ) (hc : 0 < c) {p q : ℝ[X]}, Interleaves p q → Interleaves p (C c * q) := by
    intro c hc p q ⟨hrp, hrq, hc'⟩
    refine ⟨hrp, realRooted_mul (realRooted_C c) hrq, ?_⟩
    rcases hc' with rfl | rfl | ⟨hlp, hlq, hl⟩
    · left; rfl
    · right; left; simp
    right; right
    refine ⟨hlp, by rw [leadingCoeff_C_mul' c _]; exact mul_pos hc hlq, ?_⟩
    have : sortedRoots (C c * q) = sortedRoots q := by unfold sortedRoots; rw [roots_C_mul _ hc.ne']
    rw [this]; exact hl
  have h_eq : (C a * X + C b) * f + g = [C a * (X * f), C b * f, g].sum := by
    simp; ring
  rw [h_eq]
  apply cs_nonneg_sum_realRooted
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact mul_ne_zero (C_ne_zero.mpr ha.ne') (mul_ne_zero X_ne_zero hf0)
    · exact mul_ne_zero (C_ne_zero.mpr hb.ne') hf0
    · exact hg0
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact realRooted_mul (realRooted_C a) (realRooted_mul realRooted_X hrf)
    · exact realRooted_mul (realRooted_C b) hrf
    · exact hrg
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [leadingCoeff_C_mul' a _, leadingCoeff_mul, leadingCoeff_X, one_mul]; exact mul_pos ha hlcf
    · rw [leadingCoeff_C_mul' b _]; exact mul_pos hb hlcf
    · exact hlcg
  · intro p hp q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with hp_eq | hp_eq | hp_eq <;> rcases hq with hq_eq | hq_eq | hq_eq <;> rw [hp_eq, hq_eq]
    · have hrr1 := realRooted_mul (realRooted_C a) (realRooted_mul realRooted_X hrf)
      have hlc1 : 0 < (C a * (X * f)).leadingCoeff := by
        rw [leadingCoeff_C_mul' a _, leadingCoeff_mul, leadingCoeff_X, one_mul]; exact mul_pos ha hlcf
      exact ⟨C a * (X * f), leadingCoeff_ne_zero.mp hlc1.ne',
        interleaves_refl_of_pos_lc hrr1 (Or.inr hlc1), interleaves_refl_of_pos_lc hrr1 (Or.inr hlc1)⟩
    · exact ⟨f, hf0, hscale a ha hff, hscale b hb (interleaves_refl_of_pos_lc hrf (Or.inr hlcf))⟩
    · exact ⟨g, hg0, hscale a ha hgf, interleaves_refl_of_pos_lc hrg (Or.inr hlcg)⟩
    · exact ⟨f, hf0, hscale b hb (interleaves_refl_of_pos_lc hrf (Or.inr hlcf)), hscale a ha hff⟩
    · have hrr1 := realRooted_mul (realRooted_C b) hrf
      have hlc1 : 0 < (C b * f).leadingCoeff := by rw [leadingCoeff_C_mul' b _]; exact mul_pos hb hlcf
      exact ⟨C b * f, leadingCoeff_ne_zero.mp hlc1.ne',
        interleaves_refl_of_pos_lc hrr1 (Or.inr hlc1), interleaves_refl_of_pos_lc hrr1 (Or.inr hlc1)⟩
    · exact ⟨f, hf0, hscale b hb (interleaves_refl_of_pos_lc hrf (Or.inr hlcf)), hfg'⟩
    · exact ⟨g, hg0, interleaves_refl_of_pos_lc hrg (Or.inr hlcg), hscale a ha hgf⟩
    · exact ⟨f, hf0, hfg', hscale b hb (interleaves_refl_of_pos_lc hrf (Or.inr hlcf))⟩
    · exact ⟨g, hg0, interleaves_refl_of_pos_lc hrg (Or.inr hlcg), interleaves_refl_of_pos_lc hrg (Or.inr hlcg)⟩

/-! ### Part 6: Horner compactness & converse of Lemma 8.4 -/

private lemma cauchy_root_bound {p : ℝ[X]} (hp0 : p ≠ 0) {r : ℝ} (hr : p.eval r = 0) :
    |r| ≤ 1 + (∑ j ∈ Finset.range p.natDegree, |p.coeff j|) / |p.leadingCoeff| := by
  set d := p.natDegree
  have hlc : 0 < |p.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hp0)
  by_cases h1 : |r| ≤ 1
  · linarith [div_nonneg (Finset.sum_nonneg fun j (_ : j ∈ Finset.range d) => abs_nonneg (p.coeff j)) hlc.le]
  push Not at h1
  cases hd : d with
  | zero =>
    have hd' : p.natDegree = 0 := hd
    rw [eq_C_of_natDegree_eq_zero hd', eval_C] at hr
    exact absurd (by rwa [leadingCoeff, hd']) (leadingCoeff_ne_zero.mpr hp0)
  | succ k =>
    have hd' : p.natDegree = k + 1 := hd
    have heq : p.leadingCoeff * r ^ (k + 1) = -∑ j ∈ Finset.range (k + 1), p.coeff j * r ^ j := by
      have := hr; rw [eval_eq_sum_range, hd', Finset.sum_range_succ,
        show p.coeff (k + 1) = p.leadingCoeff by rw [leadingCoeff, hd']] at this
      linarith
    have hbound : |p.leadingCoeff| * |r| ^ (k + 1) ≤ (∑ j ∈ Finset.range (k + 1), |p.coeff j|) * |r| ^ k := by
      calc |p.leadingCoeff| * |r| ^ (k + 1)
          = |p.leadingCoeff * r ^ (k + 1)| := by rw [abs_mul, abs_pow]
        _ = |∑ j ∈ Finset.range (k + 1), p.coeff j * r ^ j| := by rw [heq, abs_neg]
        _ ≤ ∑ j ∈ Finset.range (k + 1), |p.coeff j * r ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range (k + 1), |p.coeff j| * |r| ^ j :=
            Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_pow]
        _ ≤ ∑ j ∈ Finset.range (k + 1), |p.coeff j| * |r| ^ k :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ h1.le (by have := Finset.mem_range.mp hj; omega)) (abs_nonneg _)
        _ = (∑ j ∈ Finset.range (k + 1), |p.coeff j|) * |r| ^ k := (Finset.sum_mul ..).symm
    have hpos : 0 < |r| ^ k := pow_pos (by linarith) k
    have hlin : |p.leadingCoeff| * |r| ≤ ∑ j ∈ Finset.range (k + 1), |p.coeff j| := by
      rw [show |r| ^ (k + 1) = |r| * |r| ^ k by ring] at hbound; nlinarith
    linarith [(le_div_iff₀' hlc).mpr hlin]

private lemma realRooted_of_tendsto {d : ℕ} {ps : ℕ → ℝ[X]} {p : ℝ[X]}
    (hdeg_ps : ∀ n, (ps n).natDegree = d)
    (hrr_ps : ∀ n, RealRooted (ps n))
    (hdeg_p : p.natDegree = d)
    (hlim : ∀ j ≤ d, Tendsto (fun n => (ps n).coeff j) atTop (𝓝 (p.coeff j))) :
    RealRooted p := by
  by_cases hpc : p = 0
  · exact Or.inl hpc
  have hlc_lim : Tendsto (fun n => (ps n).leadingCoeff) atTop (𝓝 p.leadingCoeff) := by
    have : ∀ n, (ps n).leadingCoeff = (ps n).coeff d := fun n => by rw [leadingCoeff, hdeg_ps n]
    simp_rw [this, leadingCoeff, hdeg_p]; exact hlim d le_rfl
  have hlc_pos : 0 < |p.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hpc)
  have hev_lc : ∀ᶠ n in atTop, |p.leadingCoeff| / 2 ≤ |(ps n).leadingCoeff| :=
    hlc_lim.abs.eventually (Ici_mem_nhds (by linarith))
  have hev_c : ∀ᶠ n in atTop, ∀ j ∈ Finset.range d, |(ps n).coeff j| ≤ |p.coeff j| + 1 :=
    eventually_finset_all _ fun j hj =>
      (hlim j (by have := Finset.mem_range.mp hj; omega)).abs.eventually (Iic_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev_lc.and hev_c)
  set B := 1 + (∑ j ∈ Finset.range d, (|p.coeff j| + 1)) / (|p.leadingCoeff| / 2)
  have hps_nz : ∀ n : ℕ, ps (n + N) ≠ 0 := fun n h0 => by
    have := (hN (n + N) (by omega)).1; rw [h0, leadingCoeff_zero, abs_zero] at this; linarith
  have hps_sr_len : ∀ n : ℕ, (sortedRoots (ps (n + N))).length = d := fun n => by
    rw [sortedRoots_length (hrr_ps _) (hps_nz n), hdeg_ps]
  let rseq : ℕ → Fin d → ℝ := fun n i =>
    (sortedRoots (ps (n + N)))[i.1]'(by rw [hps_sr_len]; exact i.2)
  have hmemK : ∀ n, rseq n ∈ Set.pi Set.univ fun _ : Fin d => Set.Icc (-B) B := by
    intro n i _
    have ⟨hlcn, hcn⟩ := hN (n + N) (by omega)
    have hnz : ps (n + N) ≠ 0 := by
      intro h0; rw [h0, leadingCoeff_zero, abs_zero] at hlcn; linarith
    have hrt : (ps (n + N)).eval (rseq n i) = 0 :=
      (mem_roots hnz).mp (by rw [← sortedRoots_coe]; exact Multiset.mem_coe.mpr (List.getElem_mem _))
    have hb := cauchy_root_bound hnz hrt
    rw [hdeg_ps] at hb
    have hsum_le := Finset.sum_le_sum fun j hj => hcn j hj
    have hdiv_le : (∑ j ∈ Finset.range d, |(ps (n + N)).coeff j|) / |(ps (n + N)).leadingCoeff| ≤
        (∑ j ∈ Finset.range d, (|p.coeff j| + 1)) / (|p.leadingCoeff| / 2) :=
      div_le_div₀ (Finset.sum_nonneg fun j (_ : j ∈ Finset.range d) => by linarith [abs_nonneg (p.coeff j)])
        hsum_le (by linarith) hlcn
    have hB_eq : B = 1 + (∑ j ∈ Finset.range d, (|p.coeff j| + 1)) / (|p.leadingCoeff| / 2) := rfl
    exact abs_le.mp (by linarith)
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin d => Set.Icc (-B) B) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨r, _, φ, hφ, hrlim⟩ := hcomp.tendsto_subseq hmemK
  have hpeq : p = C p.leadingCoeff * ∏ i : Fin d, (X - C (r i)) := by
    apply Polynomial.funext; intro x
    have hl1 : Tendsto (fun n => (ps (φ n + N)).eval x) atTop (𝓝 (p.eval x)) := by
      have hev_p : p.eval x = ∑ j ∈ Finset.range (d + 1), p.coeff j * x ^ j := by
        rw [eval_eq_sum_range, hdeg_p]
      have hev_ps : ∀ n, (ps (φ n + N)).eval x = ∑ j ∈ Finset.range (d + 1), (ps (φ n + N)).coeff j * x ^ j :=
        fun n => by rw [eval_eq_sum_range, hdeg_ps]
      simp_rw [hev_ps, hev_p]
      refine tendsto_finsetSum _ fun j hj => ?_
      have hlj := hlim j (by have := Finset.mem_range.mp hj; omega)
      have hcomp := hlj.comp ((show StrictMono (fun k => φ k + N) from fun a b hab => Nat.add_lt_add_right (hφ hab) N).tendsto_atTop)
      exact hcomp.mul_const (x ^ j)
    have hl2 : Tendsto (fun n => (ps (φ n + N)).eval x) atTop
        (𝓝 ((C p.leadingCoeff * ∏ i : Fin d, (X - C (r i))).eval x)) := by
      have hev_ps : ∀ n, (ps (φ n + N)).eval x =
          (ps (φ n + N)).leadingCoeff * ∏ i : Fin d, (x - rseq (φ n) i) := fun n => by
        rw [realRooted_eval_eq_prod_sortedRoots (hrr_ps _)]
        congr 1
        have hlen : (sortedRoots (ps (φ n + N))).length = d := by
          rw [sortedRoots_length (hrr_ps _) (by
            intro h0; have := (hN (φ n + N) (by omega)).1; rw [h0, leadingCoeff_zero, abs_zero] at this; linarith),
            hdeg_ps]
        rw [show sortedRoots (ps (φ n + N)) = List.ofFn (rseq (φ n)) from
          List.ext_getElem (by simp [hlen]) fun i h1 h2 => by simp [rseq]]
        simp [List.prod_ofFn]
      simp_rw [hev_ps, eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_C]
      exact (hlc_lim.comp ((show StrictMono (fun k => φ k + N) from fun a b hab => Nat.add_lt_add_right (hφ hab) N).tendsto_atTop)).mul
        (tendsto_finsetProd _ fun i _ =>
          tendsto_const_nhds.sub ((tendsto_pi_nhds.mp hrlim) i))
    exact tendsto_nhds_unique hl1 hl2
  rw [hpeq]
  exact realRooted_mul (realRooted_C _) (by
    rw [fin_prod_eq_list_prod]
    exact realRooted_list_prod fun q hq => by
      rw [List.mem_map] at hq; obtain ⟨i, _, rfl⟩ := hq; exact realRooted_X_sub_C _)

private lemma not_realRooted_zpow_add_one {k : ℕ} (hk : 2 ≤ k) :
    ¬ RealRooted (X ^ k + 1) := by
  intro hrr
  rcases hrr with h0 | h
  · have := congrArg (coeff · k) h0
    simp only [coeff_add, coeff_X_pow, coeff_one,
      if_neg (show k ≠ 0 by omega), add_zero, coeff_zero] at this
    norm_num at this
  let θ : ℝ := Real.pi / (k : ℝ)
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hzk : z ^ k = -1 := by
    rw [← Complex.exp_nat_mul]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (k : ℂ) * ((θ : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
      simp only [θ, Complex.ofReal_div, Complex.ofReal_natCast]; field_simp [hk0]
    rw [hmul]; exact Complex.exp_pi_mul_I
  have him : z.im = 0 := h z (by simp [Polynomial.map_add, Polynomial.map_pow, hzk])
  have hzim : z.im = Real.sin θ := by simp [z, Complex.exp_ofReal_mul_I_im]
  have hsin_pos : 0 < Real.sin (Real.pi / (k : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega)))
      (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < k)))
  linarith

private lemma root_count_limit' (s D : ℕ) (ps : ℕ → ℝ[X]) (f : ℝ[X]) (K : Set ℝ)
    (hK : IsCompact K) (hf0 : f ≠ 0) (hfD : f.natDegree ≤ D)
    (hdeg : ∀ n, (ps n).natDegree ≤ D)
    (hlim : ∀ j ≤ D, Tendsto (fun n => (ps n).coeff j) atTop (𝓝 (f.coeff j)))
    (hcard : ∀ n, s ≤ ((ps n).roots.filter (· ∈ K)).card) :
    s ≤ (f.roots.filter (· ∈ K)).card := by
  induction s generalizing D ps f with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    have hpick : ∀ n, ∃ r ∈ K, (ps n).eval r = 0 ∧
        s ≤ (((ps n) /ₘ (X - C r)).roots.filter (· ∈ K)).card := by
      intro n
      obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (show 0 < ((ps n).roots.filter (· ∈ K)).card by have := hcard n; omega))
      have hrK : r ∈ K := (Multiset.mem_filter.mp hr).2
      have hrr : r ∈ (ps n).roots := (Multiset.mem_filter.mp hr).1
      have hps0 : ps n ≠ 0 := by intro h0; rw [h0] at hrr; simp at hrr
      have hrt : (ps n).eval r = 0 := (mem_roots hps0).mp hrr
      have heq := mul_divByMonic_eq_iff_isRoot.mpr hrt
      have heq' : (X - C r) * (ps n /ₘ (X - C r)) = ps n := heq
      have hrm : (ps n).roots = r ::ₘ (ps n /ₘ (X - C r)).roots := by
        conv_lhs => rw [← heq']
        rw [roots_mul (heq'.symm ▸ hps0), roots_X_sub_C]; simp
      have hfc : ((ps n).roots.filter (· ∈ K)).card =
          ((ps n /ₘ (X - C r)).roots.filter (· ∈ K)).card + 1 := by
        rw [hrm, Multiset.filter_cons_of_pos _ hrK, Multiset.card_cons]
      have hsc_n : s ≤ ((ps n /ₘ (X - C r)).roots.filter (· ∈ K)).card := by
        have := hcard n; omega
      exact ⟨r, hrK, hrt, by convert hsc_n⟩
    choose r hrK hrt hsc using hpick
    obtain ⟨a, haK, φ, hφ, halim⟩ := hK.tendsto_subseq hrK
    let qs : ℕ → ℝ[X] := fun n => ps (φ n) /ₘ (X - C (r (φ n)))
    let g : ℝ[X] := f /ₘ (X - C a)
    have hfa : f.eval a = 0 := by
      have hl1 : Tendsto (fun n => (ps (φ n)).eval (r (φ n))) atTop (𝓝 (f.eval a)) := by
        have he1 : ∀ n, (ps (φ n)).eval (r (φ n)) = ∑ j ∈ Finset.range (D + 1), (ps (φ n)).coeff j * (r (φ n)) ^ j :=
          fun n => eval_eq_sum_range' (by have := hdeg (φ n); omega) _
        have he2 : f.eval a = ∑ j ∈ Finset.range (D + 1), f.coeff j * a ^ j :=
          eval_eq_sum_range' (by omega) _
        simp_rw [he1, he2]
        exact tendsto_finsetSum _ fun j hj =>
          ((hlim j (by have := Finset.mem_range.mp hj; omega)).comp hφ.tendsto_atTop).mul (halim.pow j)
      exact tendsto_nhds_unique hl1 (by simpa [hrt] using tendsto_const_nhds)
    have hhorner : ∀ (p : ℝ[X]) (c : ℝ), p.natDegree ≤ D → p.eval c = 0 →
        ∀ j : ℕ, (p /ₘ (X - C c)).coeff j =
          ∑ i ∈ Finset.range (D - j), p.coeff (j + 1 + i) * c ^ i := by
      intro p c hpD hpc j
      have heq : (X - C c) * (p /ₘ (X - C c)) = p := mul_divByMonic_eq_iff_isRoot.mpr hpc
      set q := p /ₘ (X - C c)
      have hqD : q.natDegree < D ∨ q = 0 := by
        by_cases hq0 : q = 0
        · exact Or.inr hq0
        left; have := congrArg natDegree heq
        rw [natDegree_mul (X_sub_C_ne_zero c) hq0, natDegree_X_sub_C] at this; omega
      have hrec : ∀ m : ℕ, q.coeff m = p.coeff (m + 1) + c * q.coeff (m + 1) := fun m => by
        have := congrArg (coeff · (m + 1)) heq
        rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul] at this; linarith
      induction h : D - j generalizing j with
      | zero =>
        rw [Finset.range_zero, Finset.sum_empty]
        rcases hqD with hlt | h0
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
        · simp [h0]
      | succ k ihk =>
        rw [hrec j, ihk (j + 1) (by omega), Finset.sum_range_succ']
        simp only [pow_zero, mul_one, add_zero, Finset.mul_sum]
        rw [add_comm]; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show j + 1 + (i + 1) = j + 1 + 1 + i by omega, pow_succ]; ring
    have hg0 : g ≠ 0 := by
      intro h0; have h1 : (X - C a) * (f /ₘ (X - C a)) = f := mul_divByMonic_eq_iff_isRoot.mpr hfa
      rw [show f /ₘ (X - C a) = 0 from h0, mul_zero] at h1; exact hf0 h1.symm
    have hqs_lim : ∀ j ≤ D, Tendsto (fun n => (qs n).coeff j) atTop (𝓝 (g.coeff j)) := by
      intro j _
      have h1 : ∀ n, (qs n).coeff j = ∑ i ∈ Finset.range (D - j), (ps (φ n)).coeff (j + 1 + i) * (r (φ n)) ^ i :=
        fun n => hhorner (ps (φ n)) (r (φ n)) (hdeg (φ n)) (hrt (φ n)) j
      simp_rw [h1]; rw [hhorner f a hfD hfa j]
      exact tendsto_finsetSum _ fun i hi =>
        ((hlim (j + 1 + i) (by have := Finset.mem_range.mp hi; omega)).comp hφ.tendsto_atTop).mul (halim.pow i)
    have hih := ih D qs g hg0 (le_trans ((natDegree_divByMonic f (monic_X_sub_C _)).trans_le (Nat.sub_le _ _)) hfD)
      (fun n => le_trans ((natDegree_divByMonic _ (monic_X_sub_C _)).trans_le (Nat.sub_le _ _)) (hdeg (φ n))) hqs_lim (fun n => hsc (φ n))
    have hfeq : (X - C a) * g = f := mul_divByMonic_eq_iff_isRoot.mpr hfa
    have hrm : f.roots = a ::ₘ g.roots := by
      rw [← hfeq, roots_mul (hfeq ▸ hf0), roots_X_sub_C]; simp
    have hfc : (f.roots.filter (· ∈ K)).card = (g.roots.filter (· ∈ K)).card + 1 := by
      rw [hrm, Multiset.filter_cons_of_pos _ haK, Multiset.card_cons]
    have hih' : s ≤ (g.roots.filter (· ∈ K)).card := by convert hih
    omega

private lemma card_roots_Ioo_le_one {P : ℝ[X]} (hP0 : P ≠ 0) {u v : ℝ}
    (hderiv : ∀ x ∈ Set.Ioo u v, P.eval x = 0 → P.derivative.eval x ≠ 0)
    (hmono : ∀ x ∈ Set.Ioo u v, ∀ y ∈ Set.Ioo u v, x < y → P.eval x = 0 → P.eval y ≠ 0) :
    (P.roots.filter (· ∈ Set.Ioo u v)).card ≤ 1 := by
  by_contra hgt; push Not at hgt
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (show 0 < (P.roots.filter (· ∈ Set.Ioo u v)).card by omega))
  have hxI : x ∈ Set.Ioo u v := (Multiset.mem_filter.mp hx).2
  have hxr : P.eval x = 0 := (mem_roots hP0).mp (Multiset.mem_filter.mp hx).1
  have hcnt : P.roots.count x ≤ 1 := by
    rw [count_roots]; by_contra hm; push Not at hm
    have h1 : (X - C x) ^ 2 ∣ P := dvd_trans (pow_dvd_pow _ hm) (pow_rootMultiplicity_dvd P x)
    obtain ⟨q, hq⟩ := h1
    have hd : P.derivative.eval x = 0 := by
      rw [hq, derivative_mul, derivative_pow]; simp
    exact hderiv x hxI hxr hd
  have hle_filter : (P.roots.filter (· ∈ Set.Ioo u v)).count x ≤ 1 := by
    rw [Multiset.count_filter_of_pos hxI]; exact hcnt
  have hrem : 0 < ((P.roots.filter (· ∈ Set.Ioo u v)).erase x).card := by
    have : (P.roots.filter (· ∈ Set.Ioo u v)).card =
        ((P.roots.filter (· ∈ Set.Ioo u v)).erase x).card + 1 := by
      rw [← Multiset.card_cons, Multiset.cons_erase hx]
    omega
  obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hrem)
  have hyf : y ∈ P.roots.filter (· ∈ Set.Ioo u v) := Multiset.mem_of_mem_erase hy
  have hyI : y ∈ Set.Ioo u v := (Multiset.mem_filter.mp hyf).2
  have hyr : P.eval y = 0 := (mem_roots hP0).mp (Multiset.mem_filter.mp hyf).1
  have hyx : y ≠ x := by
    intro heq; subst heq
    have := Multiset.count_pos.mpr hy
    rw [Multiset.count_erase_self] at this; omega
  rcases lt_or_gt_of_ne hyx with hlt | hgt'
  · exact hmono y hyI x hxI hlt hyr hxr
  · exact hmono x hxI y hyI hgt' hxr hyr

-- Helper: root-count upper bound on K = [-R, r - δ] ∪ [r + δ, R] when ps n → f coeffwise
private lemma card_roots_outside_bound {f g : ℝ[X]} (hf0 : f ≠ 0) {r δ R : ℝ} (hδ : 0 < δ)
    {m : ℕ} (hrm : f.rootMultiplicity r = m)
    (hdeg : g.natDegree ≤ f.natDegree) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (((f + C (1 / (n + 1 : ℝ)) * g).roots.filter
      (· ∈ Set.Icc (-R) (r - δ) ∪ Set.Icc (r + δ) R)).card) ≤ f.natDegree - m := by
  set d := f.natDegree
  set K := Set.Icc (-R) (r - δ) ∪ Set.Icc (r + δ) R
  have hK : IsCompact K := isCompact_Icc.union isCompact_Icc
  let ps : ℕ → ℝ[X] := fun n => f + C (1 / (n + 1 : ℝ)) * g
  have hlim : ∀ j ≤ d, Tendsto (fun n => (ps n).coeff j) atTop (𝓝 (f.coeff j)) := fun j _ => by
    simp only [ps, coeff_add, coeff_C_mul]
    simpa using tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (g.coeff j))
  by_contra hinf; push Not at hinf
  have hex : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ d - m + 1 ≤ ((ps n).roots.filter (· ∈ K)).card := fun N => hinf N
  choose next hnext_ge hnext_c using hex
  let φ : ℕ → ℕ := Nat.rec (next 0) fun _ prev => next (prev + 1)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k => Nat.lt_of_succ_le (hnext_ge (φ k + 1))
  have hcard : ∀ k, d - m + 1 ≤ ((ps (φ k)).roots.filter (· ∈ K)).card := fun k => by
    cases k with
    | zero => exact hnext_c 0
    | succ k => exact hnext_c (φ k + 1)
  have hdeg_ps : ∀ k, (ps (φ k)).natDegree ≤ d := fun k =>
    le_trans (natDegree_add_le _ _) (max_le le_rfl (le_trans (natDegree_C_mul_le _ _) hdeg))
  have hres := root_count_limit' (d - m + 1) d (fun k => ps (φ k)) f K hK hf0 le_rfl hdeg_ps
    (fun j hj => (hlim j hj).comp hφ.tendsto_atTop) (fun k => by convert hcard k)
  have hr_not_K : r ∉ K := fun hm => by rcases hm with ⟨_, h1⟩ | ⟨h2, _⟩ <;> linarith
  have hmult_le : m + (f.roots.filter (· ∈ K)).card ≤ f.roots.card := by
    have h1 : Multiset.replicate m r + f.roots.filter (· ∈ K) ≤ f.roots := by
      rw [Multiset.le_iff_count]; intro x
      by_cases hxr : x = r
      · subst hxr
        rw [Multiset.count_add, Multiset.count_replicate_self,
            Multiset.count_filter_of_neg hr_not_K, add_zero, count_roots, hrm]
      · rw [Multiset.count_add, show Multiset.count x (Multiset.replicate m r) = 0 by rw [Multiset.count_replicate, if_neg (Ne.symm hxr)], zero_add]
        exact Multiset.count_le_of_le x (Multiset.filter_le _ _)
    simpa using Multiset.card_le_card h1
  have hres' : d - m + 1 ≤ (f.roots.filter (· ∈ K)).card := by convert hres
  have hcr : f.roots.card ≤ d := card_roots' f
  omega

-- Helper: small-interval bound for C t * f + g near a root r of f of multiplicity m ≥ 1 with g(r) ≠ 0
private lemma exists_delta_interval_bound {f g : ℝ[X]} (hf0 : f ≠ 0) {r : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hrm : f.rootMultiplicity r = m) (hgr : g.eval r ≠ 0) :
    ∃ δ > 0, ∀ (t : ℝ), ∀ (u v : ℝ),
      (∀ x ∈ Set.Ioo u v, x ∈ Set.Icc (r - δ) (r + δ) ∧ x ≠ r) →
      ((C t * f + g).roots.filter (· ∈ Set.Ioo u v)).card ≤ 1 := by
  obtain ⟨q, hfq⟩ := show (X - C r) ^ m ∣ f from hrm ▸ pow_rootMultiplicity_dvd f r
  have hqr : q.eval r ≠ 0 := fun h0 => by
    obtain ⟨q', hq'⟩ := dvd_iff_isRoot.mpr h0
    have := (le_rootMultiplicity_iff hf0).mpr ⟨q', by rw [hfq, hq', pow_succ]; ring⟩
    omega
  set Dpoly : ℝ[X] := (m : ℝ) • (g * q) - (X - C r) * (g.derivative * q - g * q.derivative)
  have hDr : Dpoly.eval r ≠ 0 := by
    simp only [Dpoly, eval_sub, eval_smul, eval_mul, eval_X, eval_C, sub_self, zero_mul, sub_zero, smul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (mul_ne_zero hgr hqr)
  have h1 := g.continuous.continuousAt.eventually_ne hgr
  have h2 := q.continuous.continuousAt.eventually_ne hqr
  have h3 := Dpoly.continuous.continuousAt.eventually_ne hDr
  rw [Metric.eventually_nhds_iff] at h1 h2 h3
  obtain ⟨δ1, hδ1, hh1⟩ := h1
  obtain ⟨δ2, hδ2, hh2⟩ := h2
  obtain ⟨δ3, hδ3, hh3⟩ := h3
  set δ := min (min δ1 δ2) δ3 / 2
  refine ⟨δ, by positivity, fun t u v hsub => ?_⟩
  set P := C t * f + g
  have hfr : f.eval r = 0 := by rw [hfq]; simp [zero_pow (by omega : m ≠ 0)]
  have hP0 : P ≠ 0 := fun h0 => hgr (by have := congrArg (eval r) h0; simpa [P, hfr] using this)
  have hphi_deriv : ∀ x : ℝ, x ≠ r → q.eval x ≠ 0 →
      HasDerivAt (fun x => -g.eval x / f.eval x)
        (Dpoly.eval x / ((x - r) ^ (m + 1) * (q.eval x) ^ 2)) x := by
    intro x hxr hqx
    have hfx : f.eval x = (x - r) ^ m * q.eval x := by rw [hfq]; simp
    have hfx0 : f.eval x ≠ 0 := by rw [hfx]; exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hxr)) hqx
    have hfder : f.derivative.eval x =
        (m : ℝ) * (x - r) ^ (m - 1) * q.eval x + (x - r) ^ m * q.derivative.eval x := by
      rw [hfq, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
        sub_zero, mul_one]; simp
    have hd0 := (g.hasDerivAt x).neg.div (f.hasDerivAt x) hfx0
    refine hd0.congr_deriv ?_
    have hDval : Dpoly.eval x = (m : ℝ) * g.eval x * q.eval x -
        (x - r) * (g.derivative.eval x * q.eval x - g.eval x * q.derivative.eval x) := by
      simp [Dpoly]; ring
    rw [hfx, hfder, hDval]
    have hxrm : x - r ≠ 0 := sub_ne_zero.mpr hxr
    have hm1 : (x - r) ^ m = (x - r) ^ (m - 1) * (x - r) := by rw [← pow_succ, Nat.sub_add_cancel hm]
    have hm2 : (x - r) ^ (m + 1) = (x - r) ^ (m - 1) * (x - r) ^ 2 := by rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
    simp only [Pi.neg_apply]; field_simp [hxrm, hqx]; rw [hm1, hm2]; ring
  have hball : ∀ x ∈ Set.Icc (r - δ) (r + δ), q.eval x ≠ 0 ∧ Dpoly.eval x ≠ 0 := fun x hx => by
    have hd : dist x r ≤ δ := by rw [Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hδ_2 : δ < δ2 := by
      change min (min δ1 δ2) δ3 / 2 < δ2
      linarith [min_le_left (min δ1 δ2) δ3, min_le_right δ1 δ2, hδ2, lt_min (lt_min hδ1 hδ2) hδ3]
    have hδ_3 : δ < δ3 := by
      change min (min δ1 δ2) δ3 / 2 < δ3
      linarith [min_le_right (min δ1 δ2) δ3, hδ3, lt_min (lt_min hδ1 hδ2) hδ3]
    exact ⟨hh2 (lt_of_le_of_lt hd hδ_2), hh3 (lt_of_le_of_lt hd hδ_3)⟩
  apply card_roots_Ioo_le_one hP0
  · intro x hx hPx hP'x
    have ⟨hxB, hxr⟩ := hsub x hx
    have ⟨hqx, hDx⟩ := hball x hxB
    have hP'eq : t * f.derivative.eval x + g.derivative.eval x = 0 := by
      simpa [P, derivative_add, derivative_C_mul] using hP'x
    have hPeq : t * f.eval x + g.eval x = 0 := by simpa [P] using hPx
    have hwr : g.derivative.eval x * f.eval x - g.eval x * f.derivative.eval x = 0 := by
      linear_combination f.eval x * hP'eq - f.derivative.eval x * hPeq
    have hfx : f.eval x = (x - r) ^ m * q.eval x := by rw [hfq]; simp
    have hfder : f.derivative.eval x =
        (m : ℝ) * (x - r) ^ (m - 1) * q.eval x + (x - r) ^ m * q.derivative.eval x := by
      rw [hfq, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
        sub_zero, mul_one]; simp
    rw [hfx, hfder, show (x - r) ^ m = (x - r) ^ (m - 1) * (x - r) by
      rw [← pow_succ, Nat.sub_add_cancel hm]] at hwr
    have hDval : Dpoly.eval x = (m : ℝ) * g.eval x * q.eval x -
        (x - r) * (g.derivative.eval x * q.eval x - g.eval x * q.derivative.eval x) := by
      simp [Dpoly]; ring
    have : (x - r) ^ (m - 1) * Dpoly.eval x = 0 := by rw [hDval]; linarith
    exact hDx ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hxr)))
  · intro x hx y hy hxy hPx hPy
    have hφx : -g.eval x / f.eval x = t := by
      have hfx0 : f.eval x ≠ 0 := by rw [hfq]; simp; exact ⟨fun h => absurd h (sub_ne_zero.mpr (hsub x hx).2), (hball x (hsub x hx).1).1⟩
      rw [div_eq_iff hfx0]; have : t * f.eval x + g.eval x = 0 := by simpa [P] using hPx
      linarith
    have hφy : -g.eval y / f.eval y = t := by
      have hfy0 : f.eval y ≠ 0 := by rw [hfq]; simp; exact ⟨fun h => absurd h (sub_ne_zero.mpr (hsub y hy).2), (hball y (hsub y hy).1).1⟩
      rw [div_eq_iff hfy0]; have : t * f.eval y + g.eval y = 0 := by simpa [P] using hPy
      linarith
    have hcont : ContinuousOn (fun z => -g.eval z / f.eval z) (Set.Icc x y) := fun z hz =>
      (hphi_deriv z (hsub z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩).2
        (hball z (hsub z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩).1).1).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hxy hcont (hφx.trans hφy.symm)
    have hcI : c ∈ Set.Ioo u v := ⟨lt_trans hx.1 hc.1, lt_trans hc.2 hy.2⟩
    rw [(hphi_deriv c (hsub c hcI).2 (hball c (hsub c hcI).1).1).deriv] at hc0
    exact (hball c (hsub c hcI).1).2 ((div_eq_zero_iff.mp hc0).resolve_right
      (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (hsub c hcI).2))
        (pow_ne_zero _ (hball c (hsub c hcI).1).1)))

private lemma no_mult_root_of_all_t {f g : ℝ[X]} (hf0 : f ≠ 0)
    {r : ℝ} {m : ℕ} (hm : 3 ≤ m)
    (hrm : f.rootMultiplicity r = m) (hgr : g.eval r ≠ 0)
    (hdeg : g.natDegree ≤ f.natDegree)
    (hrr : ∀ t : ℝ, 0 < t → RealRooted (C t * f + g)) : False := by
  obtain ⟨δ, hδ, hint⟩ := exists_delta_interval_bound hf0 (by omega) hrm hgr
  set d := f.natDegree
  set R := max (|r| + δ) (1 + (∑ j ∈ Finset.range d, (|f.coeff j| + 1)) / (|f.leadingCoeff| / 2))
  set K := Set.Icc (-R) (r - δ) ∪ Set.Icc (r + δ) R
  obtain ⟨N1, hN1⟩ := card_roots_outside_bound hf0 hδ hrm hdeg (R := R)
  let ps : ℕ → ℝ[X] := fun n => f + C (1 / (n + 1 : ℝ)) * g
  have hflc : 0 < |f.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hf0)
  have hlim : ∀ j ≤ d, Tendsto (fun n => (ps n).coeff j) atTop (𝓝 (f.coeff j)) := fun j _ => by
    simp only [ps, coeff_add, coeff_C_mul]
    simpa using tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (g.coeff j))
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp
    (((hlim d le_rfl).abs.eventually (Ici_mem_nhds (show |f.leadingCoeff| / 2 < |f.coeff d| by rw [← leadingCoeff]; linarith))).and
      (eventually_finset_all (Finset.range d) fun j hj =>
        (hlim j (by have := Finset.mem_range.mp hj; omega)).abs.eventually (Iic_mem_nhds (show |f.coeff j| < |f.coeff j| + 1 by linarith))))
  set n := max N1 N2
  have ⟨hlcn, hcn⟩ := hN2 n (le_max_right _ _)
  have hps_deg : (ps n).natDegree = d :=
    le_antisymm (le_trans (natDegree_add_le _ _) (max_le le_rfl (le_trans (natDegree_C_mul_le _ _) hdeg)))
      (le_natDegree_of_ne_zero fun h0 => by rw [h0, abs_zero] at hlcn; linarith)
  have hps0 : ps n ≠ 0 := fun h0 => by rw [h0, coeff_zero, abs_zero] at hlcn; linarith
  have ht : 0 < (n + 1 : ℝ) := by positivity
  have hps_eq : ps n = C (1 / (n + 1 : ℝ)) * (C (n + 1 : ℝ) * f + g) := by
    simp only [ps]; rw [mul_add, ← mul_assoc, ← C_mul]
    rw [show (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = 1 by field_simp, C_1, one_mul]
  have hps_rr : RealRooted (ps n) := by rw [hps_eq]; exact realRooted_mul (realRooted_C _) (hrr _ ht)
  have hps_roots : (ps n).roots = (C (n + 1 : ℝ) * f + g).roots := by
    rw [hps_eq, roots_C_mul _ (by positivity)]
  have hfr : f.eval r = 0 := by
    obtain ⟨q, hq⟩ := hrm ▸ pow_rootMultiplicity_dvd f r
    rw [hq]; simp [zero_pow (by omega : m ≠ 0)]
  have hall_in : ∀ x ∈ (ps n).roots, x ∈ K ∨ x ∈ Set.Ioo (r - δ) r ∨ x ∈ Set.Ioo r (r + δ) := by
    intro x hx
    have hrt := (mem_roots hps0).mp hx
    have hb := cauchy_root_bound hps0 hrt
    rw [hps_deg, leadingCoeff, hps_deg] at hb
    have hsum_le := Finset.sum_le_sum fun j hj => hcn j hj
    have hdiv_le := div_le_div₀ (Finset.sum_nonneg fun j _ => by linarith [abs_nonneg (f.coeff j)])
      hsum_le (by linarith) hlcn
    have hR2 : 1 + (∑ j ∈ Finset.range d, (|f.coeff j| + 1)) / (|f.leadingCoeff| / 2) ≤ R := le_max_right _ _
    have hxR : -R ≤ x ∧ x ≤ R := abs_le.mp (by linarith)
    have hxr : x ≠ r := fun heq => hgr (by subst heq; exact (by simpa [ps, hfr] using hrt : (n : ℝ) + 1 = 0 ∨ g.eval x = 0).resolve_left (by positivity))
    by_cases h1 : x ≤ r - δ
    · left; left; exact ⟨hxR.1, h1⟩
    by_cases h2 : r + δ ≤ x
    · left; right; exact ⟨h2, hxR.2⟩
    rcases lt_or_gt_of_ne hxr with hlt | hgt
    · right; left; exact ⟨by linarith, hlt⟩
    · right; right; exact ⟨hgt, by linarith⟩
  have hcard_tot : (ps n).roots.card ≤
      ((ps n).roots.filter (· ∈ K)).card +
      ((ps n).roots.filter (· ∈ Set.Ioo (r - δ) r)).card +
      ((ps n).roots.filter (· ∈ Set.Ioo r (r + δ))).card := by
    have hle : (ps n).roots ≤
        (ps n).roots.filter (· ∈ K) +
        (ps n).roots.filter (· ∈ Set.Ioo (r - δ) r) +
        (ps n).roots.filter (· ∈ Set.Ioo r (r + δ)) := by
      rw [Multiset.le_iff_count]; intro x
      simp only [Multiset.count_add]
      by_cases hx : x ∈ (ps n).roots
      · rcases hall_in x hx with h1 | h2 | h3
        · simp only [Multiset.count_filter, if_pos h1]; omega
        · simp only [Multiset.count_filter, if_pos h2]; omega
        · simp only [Multiset.count_filter, if_pos h3]; omega
      · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
    simpa [Multiset.card_add] using Multiset.card_le_card hle
  have h1 : ((ps n).roots.filter (· ∈ K)).card ≤ d - m := by convert hN1 n (le_max_left _ _)
  have h2 : ((ps n).roots.filter (· ∈ Set.Ioo (r - δ) r)).card ≤ 1 := by
    rw [hps_roots]; exact hint _ (r - δ) r fun x hx => ⟨⟨hx.1.le, by linarith [hx.2]⟩, ne_of_lt hx.2⟩
  have h3 : ((ps n).roots.filter (· ∈ Set.Ioo r (r + δ))).card ≤ 1 := by
    rw [hps_roots]; exact hint _ r (r + δ) fun x hx => ⟨⟨by linarith [hx.1], hx.2.le⟩, ne_of_gt hx.1⟩
  have htot : (ps n).roots.card = d := by rw [realRooted_roots_card hps_rr hps0, hps_deg]
  have hm_le_d : m ≤ d := by
    have h0 : m ≤ f.roots.card := by rw [← hrm, ← count_roots]; exact Multiset.count_le_card r f.roots
    exact le_trans h0 (card_roots' f)
  omega

-- Case r = 0, m ≥ 3 for P_t = (X + C t) * f + g with Nonnegative f, g and deg g ≤ deg f + 1
private lemma no_mult_root_zero_ge3 {f g : ℝ[X]} (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hnf : Nonnegative f) (hng : Nonnegative g)
    {m : ℕ} (hm : 3 ≤ m) (hrm : f.rootMultiplicity 0 = m) (hgr : g.eval 0 ≠ 0)
    (hdeg : g.natDegree ≤ f.natDegree + 1)
    (hlin : ∀ a b : ℝ, 0 < a → 0 < b → RealRooted ((C a * X + C b) * f + g)) : False := by
  obtain ⟨q, hfq⟩ := show (X - C (0 : ℝ)) ^ m ∣ f from hrm ▸ pow_rootMultiplicity_dvd f 0
  have hfq' : f = X ^ m * q := by simpa using hfq
  have hqr : q.eval 0 ≠ 0 := fun h0 => by
    obtain ⟨q', hq'⟩ := dvd_iff_isRoot.mpr h0
    have hdvd1 : (X - C (0 : ℝ)) ^ (m + 1) ∣ f := ⟨q', by rw [hfq, hq', pow_succ]; ring⟩
    have := (le_rootMultiplicity_iff hf0).mpr hdvd1
    omega
  set Dpoly : ℝ[X] := (m : ℝ) • (g * q) - X * (g.derivative * q - g * q.derivative)
  have hDr : Dpoly.eval 0 ≠ 0 := by
    simp only [Dpoly, eval_sub, eval_smul, eval_mul, eval_X, zero_mul, sub_zero, smul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (mul_ne_zero hgr hqr)
  -- Pick δ > 0 so on [-δ, δ], q(x) ≠ 0 and |Dpoly(x)| / (|x|^{m+1} q(x)^2) > 2
  have hcont_q := q.continuous.continuousAt (x := (0 : ℝ))
  have hcont_D := Dpoly.continuous.continuousAt (x := (0 : ℝ))
  have h1 := hcont_q.eventually_ne hqr
  have h2 : ∀ᶠ x in 𝓝 (0 : ℝ), |Dpoly.eval 0| / 2 ≤ |Dpoly.eval x| :=
    hcont_D.abs.eventually (Ici_mem_nhds (by have := abs_pos.mpr hDr; linarith))
  have h3 : ∀ᶠ x in 𝓝 (0 : ℝ), |q.eval x| ≤ |q.eval 0| + 1 :=
    hcont_q.abs.eventually (Iic_mem_nhds (by linarith))
  rw [Metric.eventually_nhds_iff] at h1 h2 h3
  obtain ⟨δ1, hδ1, hh1⟩ := h1
  obtain ⟨δ2, hδ2, hh2⟩ := h2
  obtain ⟨δ3, hδ3, hh3⟩ := h3
  set C0 : ℝ := (|Dpoly.eval 0| / 2) / (2 * (|q.eval 0| + 1) ^ 2)
  have hC0 : 0 < C0 := by have := abs_pos.mpr hDr; positivity
  set δ := min (min (min δ1 δ2) δ3 / 2) (min (1 / 2) (C0 / 2))
  have hδ : 0 < δ := by positivity
  -- Pick R > δ large enough that for x < -R, f(x) ≠ 0 and 1 + (g'f - gf')/f^2 > 0
  set W : ℝ[X] := f * f + g.derivative * f - g * f.derivative
  have hW_deg_lc : ∃ R0 > δ, ∀ x : ℝ, x ≤ -R0 → f.eval x ≠ 0 ∧ W.eval x ≠ 0 := by
    have hlc_f := nonneg_lc_pos hnf hf0
    have hlc_g := nonneg_lc_pos hng hg0
    have hW_ne : W ≠ 0 := by
      have hff_d : (f * f).natDegree = 2 * f.natDegree := by rw [natDegree_mul hf0 hf0]; omega
      have hff_lc : (f * f).coeff (2 * f.natDegree) = f.leadingCoeff ^ 2 := by
        rw [← hff_d, ← leadingCoeff, leadingCoeff_mul, sq]
      have hfd3 : 3 ≤ f.natDegree := by
        have h1 : m ≤ f.roots.card := by
          rw [← hrm, ← count_roots]
          exact Multiset.count_le_card 0 f.roots
        exact le_trans hm (le_trans h1 (card_roots' f))
      have hgf_lc : 0 ≤ (g.derivative * f - g * f.derivative).coeff (2 * f.natDegree) := by
        rcases eq_or_lt_of_le hdeg with hdg | hdg
        · have hg'_lc_ne : g.derivative.coeff f.natDegree ≠ 0 := by
            rw [coeff_derivative, show g.coeff (f.natDegree + 1) = g.leadingCoeff by rw [leadingCoeff, hdg]]
            exact mul_ne_zero hlc_g.ne' (by positivity)
          have hg'_ne : g.derivative ≠ 0 := fun h0 => hg'_lc_ne (by rw [h0, coeff_zero])
          have hd1 : (g.derivative * f).coeff (2 * f.natDegree) = (f.natDegree + 1 : ℝ) * g.leadingCoeff * f.leadingCoeff := by
            have hg'_d : g.derivative.natDegree = f.natDegree :=
              le_antisymm (by have h := natDegree_derivative_le g; omega) (le_natDegree_of_ne_zero hg'_lc_ne)
            have hmul_d : (g.derivative * f).natDegree = 2 * f.natDegree := by
              rw [natDegree_mul hg'_ne hf0, hg'_d]; omega
            rw [← hmul_d, ← leadingCoeff, leadingCoeff_mul,
                show g.derivative.leadingCoeff = ((f.natDegree : ℝ) + 1) * g.leadingCoeff by
                  rw [leadingCoeff, hg'_d, coeff_derivative,
                      show g.coeff (f.natDegree + 1) = g.leadingCoeff by rw [leadingCoeff, hdg]]; push_cast; ring]
          have hsub : f.natDegree - 1 + 1 = f.natDegree := by omega
          have hd2 : (g * f.derivative).coeff (2 * f.natDegree) = (f.natDegree : ℝ) * g.leadingCoeff * f.leadingCoeff := by
            have hf'_lc_ne : f.derivative.coeff (f.natDegree - 1) ≠ 0 := by
              rw [coeff_derivative, hsub, ← leadingCoeff]
              exact mul_ne_zero hlc_f.ne' (by positivity)
            have hf'_ne : f.derivative ≠ 0 := fun h0 => hf'_lc_ne (by rw [h0, coeff_zero])
            have hf'_d : f.derivative.natDegree = f.natDegree - 1 :=
              le_antisymm (by have h := natDegree_derivative_le f; omega) (le_natDegree_of_ne_zero hf'_lc_ne)
            have hmul_d : (g * f.derivative).natDegree = 2 * f.natDegree := by
              rw [natDegree_mul hg0 hf'_ne, hdg, hf'_d]; omega
            rw [← hmul_d, ← leadingCoeff, leadingCoeff_mul,
                show f.derivative.leadingCoeff = (f.natDegree : ℝ) * f.leadingCoeff by
                  rw [leadingCoeff, hf'_d, coeff_derivative, hsub, ← leadingCoeff]
                  have hsubR : ((f.natDegree - 1 : ℕ) : ℝ) + 1 = (f.natDegree : ℝ) := by exact_mod_cast hsub
                  rw [hsubR, mul_comm]]
            ring
          rw [coeff_sub, hd1, hd2]; nlinarith
        · have h1 : (g.derivative * f).natDegree < 2 * f.natDegree := by
            have h1a := natDegree_mul_le (p := g.derivative) (q := f)
            have h1b := natDegree_derivative_le g; omega
          have h2 : (g * f.derivative).natDegree < 2 * f.natDegree := by
            have h2a := natDegree_mul_le (p := g) (q := f.derivative)
            have h2b := natDegree_derivative_le f; omega
          rw [coeff_sub, coeff_eq_zero_of_natDegree_lt h1, coeff_eq_zero_of_natDegree_lt h2, sub_zero]
      intro h0
      have := congrArg (coeff · (2 * f.natDegree)) h0
      simp only [W, coeff_zero] at this
      rw [show (f * f + g.derivative * f - g * f.derivative).coeff (2 * f.natDegree) =
          (f * f).coeff (2 * f.natDegree) + (g.derivative * f - g * f.derivative).coeff (2 * f.natDegree) by
        simp [coeff_add, coeff_sub]; ring] at this
      rw [hff_lc] at this; nlinarith
    -- Pick R0 bigger than max of |roots| of f and W plus δ
    let R0 := max (δ + 1) (max (1 + (∑ j ∈ Finset.range f.natDegree, |f.coeff j|) / |f.leadingCoeff|)
      (1 + (∑ j ∈ Finset.range W.natDegree, |W.coeff j|) / |W.leadingCoeff|) + 1)
    refine ⟨R0, by linarith [le_max_left (δ + 1) (max (1 + (∑ j ∈ Finset.range f.natDegree, |f.coeff j|) / |f.leadingCoeff|) (1 + (∑ j ∈ Finset.range W.natDegree, |W.coeff j|) / |W.leadingCoeff|) + 1), hδ], fun x hx => ⟨?_, ?_⟩⟩
    · intro hfx
      have hb := cauchy_root_bound hf0 hfx
      have := le_max_left (1 + (∑ j ∈ Finset.range f.natDegree, |f.coeff j|) / |f.leadingCoeff|)
        (1 + (∑ j ∈ Finset.range W.natDegree, |W.coeff j|) / |W.leadingCoeff|)
      have := le_max_right (δ + 1) (max (1 + (∑ j ∈ Finset.range f.natDegree, |f.coeff j|) / |f.leadingCoeff|)
        (1 + (∑ j ∈ Finset.range W.natDegree, |W.coeff j|) / |W.leadingCoeff|) + 1)
      have := (abs_le.mp hb).1; linarith
    · intro hWx
      have hb := cauchy_root_bound hW_ne hWx
      have := le_max_right (1 + (∑ j ∈ Finset.range f.natDegree, |f.coeff j|) / |f.leadingCoeff|)
        (1 + (∑ j ∈ Finset.range W.natDegree, |W.coeff j|) / |W.leadingCoeff|)
      have := le_max_right (δ + 1) (max (1 + (∑ j ∈ Finset.range f.natDegree, |f.coeff j|) / |f.leadingCoeff|)
        (1 + (∑ j ∈ Finset.range W.natDegree, |W.coeff j|) / |W.leadingCoeff|) + 1)
      have := (abs_le.mp hb).1; linarith
  obtain ⟨R0, hR0, hR0_ne⟩ := hW_deg_lc
  set d := f.natDegree
  set R := max R0 (1 + (∑ j ∈ Finset.range d, (|f.coeff j| + 1)) / (|f.leadingCoeff| / 2) + 1)
  -- For P_t = (X + C t) * f + g = C t * f + (X * f + g):
  -- On K = [-R, -δ] ∪ [δ, R], at most d - m roots for large t!
  -- On (-δ, 0) and (0, δ), at most 1 root each!
  -- On (-∞, -R), at most 1 root (since ψ(x) = -x - g(x)/f(x) has ψ'(x) = -W(x)/f(x)^2 ≠ 0)!
  -- On (R, ∞), 0 roots (since f, g nonnegative, t > 0)!
  -- Total ≤ (d - m) + 2 + 1 = d + 3 - m ≤ d < d + 1 = deg P_t!
  set K := Set.Icc (-R) (-δ) ∪ Set.Icc δ R
  have hdeg_g1 : (X * f + g).natDegree ≤ d + 1 :=
    le_trans (natDegree_add_le _ _) (max_le (le_trans natDegree_mul_le (by rw [natDegree_X]; omega)) hdeg)
  -- Adapt root_count_limit' directly to ps n = f + (1/(n+1)) * (X*f + g), D = d + 1
  let ps : ℕ → ℝ[X] := fun n => f + C (1 / (n + 1 : ℝ)) * (X * f + g)
  have hlim : ∀ j ≤ d + 1, Tendsto (fun n => (ps n).coeff j) atTop (𝓝 (f.coeff j)) := fun j _ => by
    simp only [ps, coeff_add, coeff_C_mul]
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [one_div] using (tendsto_const_nhds (x := f.coeff j)).add (h1.mul_const ((X * f).coeff j + g.coeff j))
  have hK_bound : ∃ N, ∀ n ≥ N, ((ps n).roots.filter (· ∈ K)).card ≤ d - m := by
    by_contra hinf; push Not at hinf
    choose next hnext_ge hnext_c using fun N => hinf N
    let φ : ℕ → ℕ := Nat.rec (next 0) fun _ prev => next (prev + 1)
    have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k => Nat.lt_of_succ_le (hnext_ge (φ k + 1))
    have hcard : ∀ k, d - m + 1 ≤ ((ps (φ k)).roots.filter (· ∈ K)).card := fun k => by
      cases k with
      | zero => exact hnext_c 0
      | succ k => exact hnext_c (φ k + 1)
    have hres := root_count_limit' (d - m + 1) (d + 1) (fun k => ps (φ k)) f K
      (isCompact_Icc.union isCompact_Icc) hf0 (Nat.le_succ d)
      (fun k => le_trans (natDegree_add_le _ _) (max_le (Nat.le_succ d) (le_trans (natDegree_C_mul_le _ _) hdeg_g1)))
      (fun j hj => (hlim j hj).comp hφ.tendsto_atTop) (fun k => by convert hcard k)
    have h0_not_K : (0 : ℝ) ∉ K := fun hm => by rcases hm with ⟨_, h1⟩ | ⟨h2, _⟩ <;> linarith
    have hmult_le : m + (f.roots.filter (· ∈ K)).card ≤ f.roots.card := by
      have h1 : Multiset.replicate m 0 + f.roots.filter (· ∈ K) ≤ f.roots := by
        rw [Multiset.le_iff_count]; intro x
        by_cases hx0 : x = 0
        · subst hx0; rw [Multiset.count_add, Multiset.count_replicate_self,
            Multiset.count_filter_of_neg h0_not_K, add_zero, count_roots, hrm]
        · rw [Multiset.count_add, show Multiset.count x (Multiset.replicate m 0) = 0 by rw [Multiset.count_replicate, if_neg (Ne.symm hx0)], zero_add]
          exact Multiset.count_le_of_le x (Multiset.filter_le _ _)
      simpa using Multiset.card_le_card h1
    have hres' : d - m + 1 ≤ (f.roots.filter (· ∈ K)).card := by convert hres
    have hcr : f.roots.card ≤ d := card_roots' f
    omega
  obtain ⟨N, hN⟩ := hK_bound
  set t : ℝ := (N + 1 : ℝ)
  have ht : 0 < t := by positivity
  set P := (X + C t) * f + g
  have hP_eq : ps N = C (1 / t) * P := by
    have htinv : C (1 / t) * C t = (1 : ℝ[X]) := by
      rw [← map_mul, one_div_mul_cancel ht.ne', map_one]
    calc ps N = f + C (1 / t) * (X * f + g) := by simp [ps, t]
      _ = (C (1 / t) * C t) * f + C (1 / t) * (X * f + g) := by rw [htinv, one_mul]
      _ = C (1 / t) * P := by simp only [P]; ring
  have hP_rr : RealRooted P := by
    simpa [P] using hlin 1 t zero_lt_one ht
  have hP_deg : P.natDegree = d + 1 := by
    have hlc_pos : 0 < P.coeff (d + 1) := by
      have heq : P.coeff (d + 1) = f.leadingCoeff + g.coeff (d + 1) := by
        rw [show P = X * f + C t * f + g by simp [P]; ring, coeff_add, coeff_add, coeff_X_mul,
            coeff_C_mul, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self d), mul_zero, add_zero,
            ← leadingCoeff]
      rw [heq]; linarith [nonneg_lc_pos hnf hf0, hng (d + 1)]
    refine le_antisymm ?_ (le_natDegree_of_ne_zero hlc_pos.ne')
    exact le_trans (natDegree_add_le _ _)
      (max_le (le_trans natDegree_mul_le (by
        have : (X + C t).natDegree ≤ 1 := le_trans (natDegree_add_le _ _) (max_le natDegree_X_le (by simp))
        omega)) hdeg)
  have hP0 : P ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hP_deg; omega
  have hP_roots : P.roots = (ps N).roots := by rw [hP_eq, roots_C_mul _ (by positivity)]
  -- Bound on ψ(x) = -x - g(x)/f(x): derivative = -1 + Dpoly(x)/(x^{m+1} q(x)^2) = -W(x)/f(x)^2
  have hpsi_bound : ∀ (u v : ℝ),
      (∀ x ∈ Set.Ioo u v, f.eval x ≠ 0 ∧ W.eval x ≠ 0) →
      (P.roots.filter (· ∈ Set.Ioo u v)).card ≤ 1 := by
    intro u v hne
    have hpsi_d : ∀ x ∈ Set.Ioo u v,
        HasDerivAt (fun z => -z - g.eval z / f.eval z) (-W.eval x / (f.eval x) ^ 2) x := fun x hx => by
      have hd0 := (hasDerivAt_id x).neg.sub ((g.hasDerivAt x).div (f.hasDerivAt x) (hne x hx).1)
      refine hd0.congr_deriv ?_
      have hWv : W.eval x = (f.eval x) ^ 2 + g.derivative.eval x * f.eval x - g.eval x * f.derivative.eval x := by
        simp [W]; ring
      rw [hWv]; field_simp [(hne x hx).1]; ring
    apply card_roots_Ioo_le_one hP0
    · intro x hx hPx hP'x
      have hPeq : (x + t) * f.eval x + g.eval x = 0 := by simpa [P] using hPx
      have hP'eq : f.eval x + (x + t) * f.derivative.eval x + g.derivative.eval x = 0 := by
        have : P.derivative = f + (X + C t) * f.derivative + g.derivative := by
          simp [P, derivative_add, derivative_mul]
        have := congrArg (eval x) this; rw [hP'x] at this; simpa using this.symm
      have : W.eval x = 0 := by
        have : W.eval x = (f.eval x) ^ 2 + g.derivative.eval x * f.eval x - g.eval x * f.derivative.eval x := by
          simp [W]; ring
        rw [this]; linear_combination f.eval x * hP'eq - f.derivative.eval x * hPeq
      exact (hne x hx).2 this
    · intro x hx y hy hxy hPx hPy
      have hvx : -x - g.eval x / f.eval x = t := by
        have : (x + t) * f.eval x + g.eval x = 0 := by simpa [P] using hPx
        have hfx := (hne x hx).1; field_simp [hfx]; linarith
      have hvy : -y - g.eval y / f.eval y = t := by
        have : (y + t) * f.eval y + g.eval y = 0 := by simpa [P] using hPy
        have hfy := (hne y hy).1; field_simp [hfy]; linarith
      have hcont : ContinuousOn (fun z => -z - g.eval z / f.eval z) (Set.Icc x y) := fun z hz =>
        (hpsi_d z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hxy hcont (hvx.trans hvy.symm)
      have hcI : c ∈ Set.Ioo u v := ⟨lt_trans hx.1 hc.1, lt_trans hc.2 hy.2⟩
      rw [(hpsi_d c hcI).deriv] at hc0
      exact (hne c hcI).2 (by have := (div_eq_zero_iff.mp hc0).resolve_right (pow_ne_zero 2 (hne c hcI).1); linarith)
  have hsmall_ne : ∀ x : ℝ, |x| ≤ δ → x ≠ 0 → f.eval x ≠ 0 ∧ W.eval x ≠ 0 := by
    intro x hxd hx0
    have hdist : dist x 0 ≤ δ := by rwa [Real.dist_eq, sub_zero]
    have hδ_half0 : δ ≤ min (min δ1 δ2) δ3 / 2 := min_le_left _ _
    have hδ_min_pos : 0 < min (min δ1 δ2) δ3 := lt_min (lt_min hδ1 hδ2) hδ3
    have hqx : q.eval x ≠ 0 := hh1 (lt_of_le_of_lt hdist (by linarith [hδ_half0, hδ_min_pos, min_le_left (min δ1 δ2) δ3, min_le_left δ1 δ2]))
    have hDx : |Dpoly.eval 0| / 2 ≤ |Dpoly.eval x| := hh2 (lt_of_le_of_lt hdist (by linarith [hδ_half0, hδ_min_pos, min_le_left (min δ1 δ2) δ3, min_le_right δ1 δ2]))
    have hq_ub : |q.eval x| ≤ |q.eval 0| + 1 := hh3 (lt_of_le_of_lt hdist (by linarith [hδ_half0, hδ_min_pos, min_le_right (min δ1 δ2) δ3]))
    have hfx : f.eval x = x ^ m * q.eval x := by rw [hfq']; simp
    have hfx0 : f.eval x ≠ 0 := by rw [hfx]; exact mul_ne_zero (pow_ne_zero _ hx0) hqx
    refine ⟨hfx0, fun hW0 => ?_⟩
    have hfder : f.derivative.eval x = (m : ℝ) * x ^ (m - 1) * q.eval x + x ^ m * q.derivative.eval x := by
      rw [hfq', derivative_mul, derivative_pow, derivative_X, mul_one]; simp
    have hDval : Dpoly.eval x = (m : ℝ) * g.eval x * q.eval x -
        x * (g.derivative.eval x * q.eval x - g.eval x * q.derivative.eval x) := by simp [Dpoly]; ring
    have hWeq : W.eval x = (f.eval x) ^ 2 - x ^ (m - 1) * Dpoly.eval x := by
      have : W.eval x = (f.eval x) ^ 2 + g.derivative.eval x * f.eval x - g.eval x * f.derivative.eval x := by
        simp [W]; ring
      rw [this, hfx, hfder, hDval, show x ^ m = x ^ (m - 1) * x by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      ring
    rw [hWeq] at hW0
    have h1eq : x ^ (m + 1) * (q.eval x) ^ 2 = Dpoly.eval x := by
      have : x ^ (m - 1) * (x ^ (m + 1) * (q.eval x) ^ 2 - Dpoly.eval x) = 0 := by
        have h2 : (x ^ m * q.eval x) ^ 2 = x ^ (m - 1) * (x ^ (m + 1) * (q.eval x) ^ 2) := by
          rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, show m - 1 + (m + 1) = m * 2 by omega]
        rw [hfx] at hW0; linarith
      linarith [(mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hx0)]
    have hδ_half : δ ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_C0 : δ ≤ C0 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hx_le1 : |x| ≤ 1 := by linarith
    have hx_pow : |x| ^ (m + 1) ≤ |x| := by
      calc |x| ^ (m + 1) = |x| * |x| ^ m := by ring
        _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hx_le1) (abs_nonneg _)
        _ = |x| := mul_one _
    have hq_sq : (q.eval x) ^ 2 ≤ (|q.eval 0| + 1) ^ 2 := by
      nlinarith [sq_abs (q.eval x), abs_nonneg (q.eval x), abs_nonneg (q.eval 0)]
    have hD_le : |Dpoly.eval x| ≤ |x| * (|q.eval 0| + 1) ^ 2 := by
      have : |Dpoly.eval x| = |x| ^ (m + 1) * (q.eval x) ^ 2 := by
        rw [← h1eq, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (q.eval x))]
      rw [this]; exact mul_le_mul hx_pow hq_sq (sq_nonneg _) (abs_nonneg _)
    have hpos_q : 0 < (|q.eval 0| + 1) ^ 2 := by positivity
    have hC0_eq : C0 * (|q.eval 0| + 1) ^ 2 = |Dpoly.eval 0| / 4 := by
      simp only [C0]; field_simp [hpos_q.ne']; ring
    have : |Dpoly.eval 0| / 2 ≤ |Dpoly.eval 0| / 8 := by
      calc |Dpoly.eval 0| / 2 ≤ |Dpoly.eval x| := hDx
        _ ≤ |x| * (|q.eval 0| + 1) ^ 2 := hD_le
        _ ≤ δ * (|q.eval 0| + 1) ^ 2 := mul_le_mul_of_nonneg_right hxd hpos_q.le
        _ ≤ (C0 / 2) * (|q.eval 0| + 1) ^ 2 := mul_le_mul_of_nonneg_right hδ_C0 hpos_q.le
        _ = |Dpoly.eval 0| / 8 := by linarith
    linarith [abs_pos.mpr hDr]
  -- Partition ALL roots of P into (-∞, -R), K, (-δ, 0), (0, δ); none can be 0 or > R!
  have hcard_tot : P.roots.card ≤
      (P.roots.filter (· < -R)).card +
      (P.roots.filter (· ∈ K)).card +
      (P.roots.filter (· ∈ Set.Ioo (-δ) 0)).card +
      (P.roots.filter (· ∈ Set.Ioo 0 δ)).card := by
    have hle : P.roots ≤
        P.roots.filter (· < -R) +
        P.roots.filter (· ∈ K) +
        P.roots.filter (· ∈ Set.Ioo (-δ) 0) +
        P.roots.filter (· ∈ Set.Ioo 0 δ) := by
      rw [Multiset.le_iff_count]; intro x
      simp only [Multiset.count_add]
      by_cases hx : x ∈ P.roots
      · have hrt := (mem_roots hP0).mp hx
        have hx0 : x ≠ 0 := fun h => by
          subst h; have hfr : f.eval 0 = 0 := by rw [hfq']; simp [zero_pow (by omega : m ≠ 0)]
          exact hgr (by simpa [P, hfr] using hrt)
        have hx_leR : x ≤ R := by
          by_contra hgt; push Not at hgt
          have hpos : 0 < x := by
            have hR0_le : R0 ≤ R := le_max_left _ _
            linarith [hR0, hR0_le, hgt]
          have hPpos : 0 < P.eval x := by
            simp only [P, eval_add, eval_mul, eval_X, eval_C]
            linarith [mul_pos (by linarith : 0 < x + t) (nonneg_eval_pos_of_pos hnf hf0 hpos),
              nonneg_eval_pos_of_pos hng hg0 hpos]
          exact absurd hrt hPpos.ne'
        by_cases h1 : x < -R
        · rw [Multiset.count_filter, if_pos h1]; omega
        by_cases h2 : x ≤ -δ
        · have hK : x ∈ K := Or.inl ⟨by linarith, h2⟩
          rw [Multiset.count_filter (p := (· ∈ K)), if_pos hK]; omega
        by_cases h3 : δ ≤ x
        · have hK : x ∈ K := Or.inr ⟨h3, hx_leR⟩
          rw [Multiset.count_filter (p := (· ∈ K)), if_pos hK]; omega
        rcases lt_or_gt_of_ne hx0 with hlt | hgt
        · have hI : x ∈ Set.Ioo (-δ) 0 := ⟨by linarith, hlt⟩
          rw [Multiset.count_filter (p := (· ∈ Set.Ioo (-δ) 0)), if_pos hI]; omega
        · have hI : x ∈ Set.Ioo 0 δ := ⟨hgt, by linarith⟩
          rw [Multiset.count_filter (p := (· ∈ Set.Ioo 0 δ)), if_pos hI]; omega
      · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
    simpa [Multiset.card_add] using Multiset.card_le_card hle
  -- Bound (P.roots.filter (· < -R)).card ≤ 1 using hpsi_bound on (-M, -R) for huge M
  have hb_neg : (P.roots.filter (· < -R)).card ≤ 1 := by
    set B := 1 + (∑ j ∈ Finset.range P.natDegree, |P.coeff j|) / |P.leadingCoeff|
    set M := max (R + 1) (B + 1)
    have hsub : P.roots.filter (· < -R) = P.roots.filter (· ∈ Set.Ioo (-M) (-R)) := by
      refine Multiset.filter_congr fun x hx => ⟨fun hlt => ⟨?_, hlt⟩, fun h => h.2⟩
      have hb := cauchy_root_bound hP0 ((mem_roots hP0).mp hx)
      have := (abs_le.mp hb).1; have := le_max_right (R + 1) (B + 1); linarith
    rw [hsub]
    exact hpsi_bound (-M) (-R) fun x hx => hR0_ne x (by
      have h1 : R0 ≤ R := le_max_left _ _
      linarith [hx.2, h1])
  have hb_K : (P.roots.filter (· ∈ K)).card ≤ d - m := by rw [hP_roots]; convert hN N le_rfl
  have hb_L : (P.roots.filter (· ∈ Set.Ioo (-δ) 0)).card ≤ 1 :=
    hpsi_bound (-δ) 0 fun x hx => hsmall_ne x (abs_le.mpr ⟨hx.1.le, by linarith [hx.2]⟩) hx.2.ne
  have hb_R : (P.roots.filter (· ∈ Set.Ioo 0 δ)).card ≤ 1 :=
    hpsi_bound 0 δ fun x hx => hsmall_ne x (abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩) hx.1.ne'
  have htot : P.roots.card = d + 1 := by rw [realRooted_roots_card hP_rr hP0, hP_deg]
  have hm_le_d : m ≤ d := by
    have h1 : m ≤ f.roots.card := by rw [← hrm, ← count_roots]; exact Multiset.count_le_card 0 f.roots
    exact le_trans h1 (card_roots' f)
  omega

-- Core Lemma 8.4 step when f has all roots strictly negative (no Nonnegative needed!)
private lemma interleaves_of_neg_roots :
    ∀ (N : ℕ) (f g : ℝ[X]), f.natDegree ≤ N → f ≠ 0 → g ≠ 0 →
      0 < f.leadingCoeff → 0 < g.leadingCoeff → RealRooted f →
      f.natDegree ≤ g.natDegree → g.natDegree ≤ f.natDegree + 1 →
      (∀ r : ℝ, f.eval r = 0 → r < 0) →
      (∀ a b : ℝ, 0 < a → 0 < b → RealRooted ((C a * X + C b) * f + g)) →
      Interleaves f g := by
  intro N
  induction N with
  | zero =>
    intro f g hfd hf0 hg0 hlcf hlcg hrf hd1 hd2 _ _
    have hdeg0 : f.natDegree = 0 := by omega
    have hrg : RealRooted g := by
      exact realRooted_of_natDegree_le_one (by omega : g.natDegree ≤ 1)
    refine ⟨hrf, hrg, Or.inr (Or.inr ⟨hlcf, hlcg, ?_⟩)⟩
    dsimp only
    simp only [sortedRoots_eq_nil_of_natDegree_zero hdeg0, sortedRoots_length hrg hg0, List.length_nil]
    exact ⟨Nat.zero_le _, by omega, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | succ N ih =>
    intro f g hfd hf0 hg0 hlcf hlcg hrf hd1 hd2 hneg hlin
    by_cases hcom : ∃ r : ℝ, f.eval r = 0 ∧ g.eval r = 0
    · obtain ⟨r, hfr, hgr⟩ := hcom
      set f' := f /ₘ (X - C r)
      set g' := g /ₘ (X - C r)
      have hfeq : (X - C r) * f' = f := mul_divByMonic_eq_iff_isRoot.mpr hfr
      have hgeq : (X - C r) * g' = g := mul_divByMonic_eq_iff_isRoot.mpr hgr
      have hf'0 : f' ≠ 0 := fun h0 => hf0 (by rw [h0, mul_zero] at hfeq; exact hfeq.symm)
      have hg'0 : g' ≠ 0 := fun h0 => hg0 (by rw [h0, mul_zero] at hgeq; exact hgeq.symm)
      have hdf' : f'.natDegree + 1 = f.natDegree := by
        have := congrArg natDegree hfeq; rw [natDegree_mul (X_sub_C_ne_zero r) hf'0, natDegree_X_sub_C] at this; omega
      have hdg' : g'.natDegree + 1 = g.natDegree := by
        have := congrArg natDegree hgeq; rw [natDegree_mul (X_sub_C_ne_zero r) hg'0, natDegree_X_sub_C] at this; omega
      have hlcf' : 0 < f'.leadingCoeff := by
        have := congrArg leadingCoeff hfeq; rw [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] at this; linarith
      have hlcg' : 0 < g'.leadingCoeff := by
        have := congrArg leadingCoeff hgeq; rw [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] at this; linarith
      have hrf' := realRooted_of_dvd hrf hf0 ⟨X - C r, by rw [mul_comm, hfeq]⟩
      have hneg' : ∀ s, f'.eval s = 0 → s < 0 := fun s hs => hneg s (by rw [← hfeq]; simp [hs])
      have hlin' : ∀ a b : ℝ, 0 < a → 0 < b → RealRooted ((C a * X + C b) * f' + g') := fun a b ha hb => by
        have hP := hlin a b ha hb
        have hPeq : (C a * X + C b) * f + g = (X - C r) * ((C a * X + C b) * f' + g') := by
          conv_lhs => rw [← hfeq, ← hgeq]
          ring
        have hP0 : (C a * X + C b) * f + g ≠ 0 := by
          intro h0
          have h1 : ((C a * X + C b) * f).natDegree = f.natDegree + 1 := by
            rw [natDegree_mul (fun h => by have := congrArg (coeff · 1) h; simp [ha.ne'] at this) hf0]
            rw [linear_natDegree_eq_one ha.ne']; omega
          have hlc_P : 0 < ((C a * X + C b) * f + g).coeff (f.natDegree + 1) := by
            rw [coeff_add]
            have h1lc : ((C a * X + C b) * f).coeff (f.natDegree + 1) = a * f.leadingCoeff := by
              rw [← h1, ← leadingCoeff, leadingCoeff_mul, linear_leadingCoeff ha.ne']
            rw [h1lc]
            rcases eq_or_lt_of_le hd2 with he | hl
            · rw [← he, ← leadingCoeff]; nlinarith
            · rw [coeff_eq_zero_of_natDegree_lt hl]; nlinarith
          rw [h0, coeff_zero] at hlc_P; linarith
        have hP' : RealRooted ((X - C r) * ((C a * X + C b) * f' + g')) := hPeq ▸ hP
        exact realRooted_of_dvd hP' (hPeq ▸ hP0) ⟨X - C r, by ring⟩
      have hih := ih f' g' (by omega) hf'0 hg'0 hlcf' hlcg' hrf' (by omega) (by omega) hneg' hlin'
      rw [← hfeq, ← hgeq]
      exact interleaves_mul_left (realRooted_X_sub_C r) (Or.inr (by rw [leadingCoeff_X_sub_C]; exact zero_lt_one)) hih
    -- No common roots: every root r of f has r < 0 and g(r) ≠ 0
    push Not at hcom
    by_cases hdf0 : f.natDegree = 0
    · have hrg : RealRooted g := by
        exact realRooted_of_natDegree_le_one (by omega : g.natDegree ≤ 1)
      refine ⟨hrf, hrg, Or.inr (Or.inr ⟨hlcf, hlcg, ?_⟩)⟩
      dsimp only
      simp only [sortedRoots_eq_nil_of_natDegree_zero hdf0, sortedRoots_length hrg hg0, List.length_nil]
      exact ⟨Nat.zero_le _, by omega, fun _ h => by simp at h, fun _ h => by simp at h⟩
    have hsimple : ∀ r : ℝ, f.eval r = 0 → f.rootMultiplicity r = 1 := by
      intro r hfr
      have hpos : 1 ≤ f.rootMultiplicity r := (le_rootMultiplicity_iff hf0).mpr (by simpa using dvd_iff_isRoot.mpr hfr)
      by_contra hne1
      have hge2 : 2 ≤ f.rootMultiplicity r := by omega
      have hrl : r < 0 := hneg r hfr
      have hgr : g.eval r ≠ 0 := hcom r hfr
      set f1 := (X - C r) * f
      have hf10 : f1 ≠ 0 := mul_ne_zero (X_sub_C_ne_zero r) hf0
      have hf1m : f1.rootMultiplicity r = f.rootMultiplicity r + 1 := by
        rw [rootMultiplicity_mul hf10, rootMultiplicity_X_sub_C, if_pos rfl]; omega
      have hf1deg : g.natDegree ≤ f1.natDegree := by
        rw [natDegree_mul (X_sub_C_ne_zero r) hf0, natDegree_X_sub_C]; omega
      exact no_mult_root_of_all_t hf10 (by omega) hf1m hgr hf1deg fun t ht => by
        have := hlin t (t * (-r)) ht (mul_pos ht (by linarith))
        convert this using 1; simp [f1, map_mul, map_neg]; ring
    set α := sortedRoots f
    have hαlen : α.length = f.natDegree := sortedRoots_length hrf hf0
    have hαs := sortedRoots_pairwise f
    have hα_nodup : α.Nodup := by
      rw [List.nodup_iff_count_le_one]
      intro x
      have hcnt_eq : α.count x = f.roots.count x := by
        rw [← sortedRoots_coe, Multiset.coe_count]
      rw [hcnt_eq, count_roots]
      by_cases hx : f.eval x = 0
      · exact le_of_eq (hsimple x hx)
      · rw [rootMultiplicity_eq_zero hx]; exact Nat.zero_le 1
    have hstrict : ∀ (i j : ℕ) (hi : i < α.length) (hj : j < α.length), i < j → α[j] < α[i] := by
      intro i j hi hj hij
      have hge := (List.pairwise_iff_getElem.mp hαs) i j hi hj hij
      refine lt_of_le_of_ne hge fun heq => ?_
      have hfin := hα_nodup.getElem_inj_iff.mp heq.symm
      omega
    -- Sign of f'(α[k]) is (-1)^k, and laguerre_ineq gives g(α[k]) * f'(α[k]) < 0
    have hg_sign : ∀ (k : ℕ) (hk : k < α.length), 0 < (-1 : ℝ) ^ (k + 1) * g.eval α[k] := by
      intro k hk
      have hrk : f.eval α[k] = 0 :=
        (mem_roots hf0).mp (by rw [← sortedRoots_coe]; exact Multiset.mem_coe.mpr (List.getElem_mem hk))
      have hrl : α[k] < 0 := hneg α[k] hrk
      have hgr : g.eval α[k] ≠ 0 := hcom α[k] hrk
      -- Compute sign of f'(α[k]) = lc(f) * ∏_{j ≠ k} (α[k] - α[j])
      have hf'_eq : f.derivative.eval α[k] =
          f.leadingCoeff * ((α.erase α[k]).map fun r => α[k] - r).prod := by
        have hfeq := realRooted_eq_prod_sortedRoots hrf
        have herase : ((α.map fun r => X - C r).prod) =
            (X - C α[k]) * ((α.erase α[k]).map fun r => X - C r).prod := by
          have := ((List.perm_cons_erase (List.getElem_mem hk)).map fun r => X - C r).prod_eq
          simpa using this
        have : f = C f.leadingCoeff * ((X - C α[k]) * ((α.erase α[k]).map fun r => X - C r).prod) := by
          rw [← herase]; exact hfeq
        conv_lhs => rw [this]
        rw [derivative_C_mul, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
        simp [eval_list_prod, List.map_map, Function.comp_def]
      have hf'_sign : 0 < (-1 : ℝ) ^ k * f.derivative.eval α[k] := by
        rw [hf'_eq]
        obtain ⟨idx, hidx, hαidx, hαlt, hαge, hαlen_e, hαget_e⟩ :=
          list_erase_spec α[k] α hαs (List.getElem_mem hk)
        have hidx_eq : idx = k := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · linarith [hstrict idx k hidx hk hlt, hαidx]
          · linarith [hstrict k idx hk hidx hgt, hαidx]
        subst hidx_eq
        have hprod_pos : ∀ (l : List ℝ) (m : ℕ),
            (∀ (j : ℕ) (hj : j < l.length), j < m → α[idx] < l[j]) →
            (∀ (j : ℕ) (hj : j < l.length), m ≤ j → l[j] < α[idx]) →
            m ≤ l.length →
            0 < (-1 : ℝ) ^ m * (l.map fun r => α[idx] - r).prod := by
          intro l; induction l with
          | nil =>
            intro m _ _ hm
            have hm0 : m = 0 := by simp at hm; omega
            subst hm0; simp
          | cons a t iht =>
            intro m hgt hlt hm; simp only [List.map_cons, List.prod_cons]
            cases m with
            | zero =>
              have := iht 0 (fun _ _ h => by omega)
                (fun j hj _ => hlt (j + 1) (by simp at hj ⊢; omega) (Nat.zero_le _)) (Nat.zero_le _)
              simp only [pow_zero, one_mul] at this ⊢
              exact mul_pos (sub_pos.mpr (hlt 0 (Nat.zero_lt_succ _) le_rfl)) this
            | succ m =>
              have := iht m (fun j hj h => hgt (j + 1) (by simp at hj ⊢; omega) (Nat.succ_lt_succ h))
                (fun j hj h => hlt (j + 1) (by simp at hj ⊢; omega) (Nat.succ_le_succ h)) (by simp at hm; omega)
              rw [show (-1 : ℝ) ^ (m + 1) * ((α[idx] - a) * (t.map fun r => α[idx] - r).prod) =
                  -(α[idx] - a) * ((-1 : ℝ) ^ m * (t.map fun r => α[idx] - r).prod) by ring]
              have h0 : α[idx] < a := hgt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
              exact mul_pos (by linarith) this
        have hp := hprod_pos (α.erase α[idx]) idx
          (fun j hj hji => by
            rw [hαget_e j (by omega), dif_pos hji]; exact hstrict j idx (by omega) hk hji)
          (fun j hj hji => by
            rw [hαget_e j (by omega), dif_neg (by omega)]; exact hstrict idx (j + 1) hk (by omega) (by omega))
          (by omega)
        rw [show (-1 : ℝ) ^ idx * (f.leadingCoeff * ((α.erase α[idx]).map fun r => α[idx] - r).prod) =
            f.leadingCoeff * ((-1 : ℝ) ^ idx * ((α.erase α[idx]).map fun r => α[idx] - r).prod) by ring]
        exact mul_pos hlcf hp
      -- Apply laguerre_ineq to P_t = C t * (X - C α[k]) * f + g at x = α[k]
      have hprod_neg : g.eval α[k] * f.derivative.eval α[k] ≤ 0 := by
        by_contra hpos; push Not at hpos
        set t : ℝ := ((g.derivative.eval α[k]) ^ 2 - g.eval α[k] * g.derivative.derivative.eval α[k]) /
          (2 * (g.eval α[k] * f.derivative.eval α[k])) + 1
        set t' := max t 1
        have ht' : 0 < t' := by positivity
        set P := C t' * ((X - C α[k]) * f) + g
        have hPrr : RealRooted P := by
          have := hlin t' (t' * (-α[k])) ht' (mul_pos ht' (by linarith))
          convert this using 1; simp [P, map_mul, map_neg]; ring
        have hlag := laguerre_ineq hPrr α[k]
        have hP0 : P.eval α[k] = g.eval α[k] := by simp [P, hrk]
        have hP1 : P.derivative.eval α[k] = g.derivative.eval α[k] := by
          simp [P, derivative_add, derivative_C_mul, derivative_mul, hrk]
        have hP2 : P.derivative.derivative.eval α[k] =
            2 * t' * f.derivative.eval α[k] + g.derivative.derivative.eval α[k] := by
          have hd1 : P.derivative = C t' * (f + (X - C α[k]) * f.derivative) + g.derivative := by
            simp [P, derivative_add, derivative_C_mul, derivative_mul]
          rw [hd1]; simp [derivative_add, derivative_C_mul, derivative_mul]; ring
        rw [hP0, hP1, hP2] at hlag
        have ht_ge : t ≤ t' := le_max_left _ _
        have h2p : 0 < 2 * (g.eval α[k] * f.derivative.eval α[k]) := by linarith
        have := (div_lt_iff₀ h2p).mp (show ((g.derivative.eval α[k]) ^ 2 - g.eval α[k] * g.derivative.derivative.eval α[k]) /
          (2 * (g.eval α[k] * f.derivative.eval α[k])) < t' by linarith)
        nlinarith
      have hf'_ne : f.derivative.eval α[k] ≠ 0 := fun h0 => by simp [h0] at hf'_sign
      have hneg_gf : g.eval α[k] * f.derivative.eval α[k] < 0 :=
        lt_of_le_of_ne hprod_neg (mul_ne_zero hgr hf'_ne)
      have hsq : 0 < ((-1 : ℝ) ^ k * f.derivative.eval α[k]) ^ 2 := sq_pos_of_pos hf'_sign
      have heq : ((-1 : ℝ) ^ (k + 1) * g.eval α[k]) * ((-1 : ℝ) ^ k * f.derivative.eval α[k]) =
          -(g.eval α[k] * f.derivative.eval α[k]) := by
        rw [pow_succ]; simp only [mul_assoc]
        have : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        nlinarith
      nlinarith
    -- IVT gives all g.natDegree roots strictly interlaced with α!
    have hαpos : 0 < α.length := by omega
    obtain ⟨M, hMgt, hMpos⟩ := exists_large_pos_eval g hlcg (α[0]'hαpos)
    rcases eq_or_lt_of_le hd1 with hdeq | hdsucc
    · let pts : Fin (g.natDegree + 1) → ℝ := fun i =>
        if hi : i.1 < g.natDegree then α[g.natDegree - 1 - i.1]'(by omega) else M
      obtain ⟨hrg, r, hr_mem, hgsr⟩ := exists_roots_of_sign_changes rfl hlcg pts (fun i j hij => by
        dsimp only [pts]; split_ifs with hi hj
        · exact hstrict (g.natDegree - 1 - j.1) (g.natDegree - 1 - i.1) (by omega) (by omega) (by omega)
        · have h0le : α[g.natDegree - 1 - i.1]'(by omega) ≤ α[0]'hαpos := by
            by_cases hz : g.natDegree - 1 - i.1 = 0
            · exact le_of_eq (by congr 1)
            · exact le_of_lt (hstrict 0 (g.natDegree - 1 - i.1) hαpos (by omega) (by omega))
          linarith
        · omega
        · omega) (fun i => by
        dsimp only [pts]; split_ifs with hi
        · rw [show g.natDegree - i.1 = (g.natDegree - 1 - i.1) + 1 by omega]
          exact hg_sign (g.natDegree - 1 - i.1) (by omega)
        · rw [show g.natDegree - i.1 = 0 by omega, pow_zero, one_mul]; exact hMpos)
      refine ⟨hrf, hrg, Or.inr (Or.inr ⟨hlcf, hlcg, ?_⟩)⟩
      dsimp only
      have hlen_sr : (sortedRoots f).length = f.natDegree := hαlen
      rw [hgsr]
      refine ⟨by simp only [List.length_ofFn, hlen_sr]; omega, by simp only [List.length_ofFn, hlen_sr]; omega, fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
      · have hk1' : k < f.natDegree := hlen_sr ▸ hk1
        have hk2' : k < g.natDegree := by simpa only [List.length_ofFn] using hk2
        simp only [List.getElem_ofFn]
        have h1 := (hr_mem ⟨g.natDegree - 1 - k, by omega⟩).1
        dsimp only [pts] at h1
        rw [dif_pos (by omega)] at h1
        have hi : g.natDegree - 1 - (g.natDegree - 1 - k) = k := by omega
        simp only [hi] at h1; exact h1.le
      · have hk1' : k < f.natDegree := hlen_sr ▸ hk1
        have hk2' : k + 1 < g.natDegree := by simpa only [List.length_ofFn] using hk2
        simp only [List.getElem_ofFn]
        have h2 := (hr_mem ⟨g.natDegree - 1 - (k + 1), by omega⟩).2
        dsimp only [pts] at h2
        rw [dif_pos (by omega)] at h2
        have hi : g.natDegree - 1 - (g.natDegree - 1 - (k + 1) + 1) = k := by omega
        simp only [hi] at h2; exact h2.le
    · have hdeq : g.natDegree = f.natDegree + 1 := by omega
      obtain ⟨L, hLlt, hLpos⟩ := exists_large_neg_eval g hg0 hlcg (α[f.natDegree - 1]'(by omega))
      let pts : Fin (g.natDegree + 1) → ℝ := fun i =>
        if h0 : i.1 = 0 then L
        else if hi : i.1 ≤ f.natDegree then α[f.natDegree - i.1]'(by omega)
        else M
      obtain ⟨hrg, r, hr_mem, hgsr⟩ := exists_roots_of_sign_changes rfl hlcg pts (fun i j hij => by
        dsimp only [pts]; split_ifs with h0i h0j hii hji
        · omega
        · have hle : α[f.natDegree - 1]'(by omega) ≤ α[f.natDegree - j.1]'(by omega) := by
            by_cases he : j.1 = 1
            · exact le_of_eq (by congr 1; omega)
            · exact le_of_lt (hstrict (f.natDegree - j.1) (f.natDegree - 1) (by omega) (by omega) (by omega))
          linarith
        · have h0le : α[f.natDegree - 1]'(by omega) ≤ α[0]'hαpos := by
            by_cases he : f.natDegree - 1 = 0
            · exact le_of_eq (by congr 1)
            · exact le_of_lt (hstrict 0 (f.natDegree - 1) hαpos (by omega) (by omega))
          linarith
        · omega
        · exact hstrict (f.natDegree - j.1) (f.natDegree - i.1) (by omega) (by omega) (by omega)
        · have h0le : α[f.natDegree - i.1]'(by omega) ≤ α[0]'hαpos := by
            by_cases he : f.natDegree - i.1 = 0
            · exact le_of_eq (by congr 1)
            · exact le_of_lt (hstrict 0 (f.natDegree - i.1) hαpos (by omega) (by omega))
          linarith
        · omega
        · omega
        · omega) (fun i => by
        dsimp only [pts]; split_ifs with h0i hii
        · rw [h0i, Nat.sub_zero]; exact hLpos
        · rw [show g.natDegree - i.1 = (f.natDegree - i.1) + 1 by omega]
          exact hg_sign (f.natDegree - i.1) (by omega)
        · rw [show g.natDegree - i.1 = 0 by omega, pow_zero, one_mul]; exact hMpos)
      refine ⟨hrf, hrg, Or.inr (Or.inr ⟨hlcf, hlcg, ?_⟩)⟩
      dsimp only
      have hlen_sr : (sortedRoots f).length = f.natDegree := hαlen
      rw [hgsr]
      refine ⟨by simp only [List.length_ofFn, hlen_sr]; omega, by simp only [List.length_ofFn, hlen_sr]; omega, fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
      · have hk1' : k < f.natDegree := hlen_sr ▸ hk1
        have hk2' : k < g.natDegree := by simpa only [List.length_ofFn] using hk2
        simp only [List.getElem_ofFn]
        have h1 := (hr_mem ⟨g.natDegree - 1 - k, by omega⟩).1
        dsimp only [pts] at h1
        rw [dif_neg (by omega), dif_pos (by omega)] at h1
        have hi : f.natDegree - (g.natDegree - 1 - k) = k := by omega
        simp only [hi] at h1; exact h1.le
      · have hk1' : k < f.natDegree := hlen_sr ▸ hk1
        have hk2' : k + 1 < g.natDegree := by simpa only [List.length_ofFn] using hk2
        simp only [List.getElem_ofFn]
        have h2 := (hr_mem ⟨g.natDegree - 1 - (k + 1), by omega⟩).2
        dsimp only [pts] at h2
        rw [dif_neg (by omega), dif_pos (by omega)] at h2
        have hi : f.natDegree - (g.natDegree - 1 - (k + 1) + 1) = k := by omega
        simp only [hi] at h2; exact h2.le

private lemma linear_realRooted_imp_interleaves :
    ∀ (N : ℕ) (f g : ℝ[X]), f.natDegree ≤ N → Nonnegative f → Nonnegative g →
      (∀ a b : ℝ, 0 < a → 0 < b → RealRooted ((C a * X + C b) * f + g)) →
      Interleaves f g := by
  intro N
  induction N with
  | zero =>
    intro f g hfd hnf hng hlin
    by_cases hf0 : f = 0
    · subst hf0; exact ⟨realRooted_zero, by simpa using hlin 1 1 zero_lt_one zero_lt_one, Or.inl rfl⟩
    by_cases hg0 : g = 0
    · subst hg0
      exact ⟨by rw [eq_C_of_natDegree_eq_zero (p := f) (by omega)]; exact realRooted_C _, realRooted_zero, Or.inr (Or.inl rfl)⟩
    have hlcf := nonneg_lc_pos hnf hf0
    have hlcg := nonneg_lc_pos hng hg0
    have hdeg_le2 : g.natDegree ≤ f.natDegree + 1 := by
      by_contra hgt; push Not at hgt
      set k := g.natDegree - f.natDegree
      have hk2 : 2 ≤ k := by omega
      set d := g.natDegree
      let ps : ℕ → ℝ[X] := fun n =>
        let R : ℝ := n + 2
        let b : ℝ := (g.leadingCoeff / f.leadingCoeff) * R ^ k
        C (1 / (g.leadingCoeff * R ^ d)) * ((C 1 * X + C b) * f + g).comp (C R * X)
      have hcc := coeff_comp_CR_X
      have hdeg_ps : ∀ n, (ps n).natDegree = d := fun n => by
        set R : ℝ := n + 2; have hRpos : 0 < R := by positivity
        set b : ℝ := (g.leadingCoeff / f.leadingCoeff) * R ^ k
        have hd_lin : ((C 1 * X + C b) * f).natDegree < d :=
          lt_of_le_of_lt (natDegree_mul_le) (by
            have : (C 1 * X + C b).natDegree ≤ 1 := le_trans (natDegree_add_le _ _) (max_le (le_trans (natDegree_C_mul_le _ _) natDegree_X_le) (by simp))
            omega)
        have hCRX : (C R * X).natDegree = 1 := by simpa using linear_natDegree_eq_one (b := 0) hRpos.ne'
        rw [natDegree_C_mul (by positivity), natDegree_comp, hCRX, mul_one,
            natDegree_add_eq_right_of_natDegree_lt hd_lin]
      have hrr_ps : ∀ n, RealRooted (ps n) := fun n => by
        set R : ℝ := n + 2; have hRpos : 0 < R := by positivity
        have h2 := realRooted_of_comp_linear (hlin 1 ((g.leadingCoeff / f.leadingCoeff) * R ^ k) zero_lt_one (by positivity))
          (a := R) (b := 0) hRpos.ne'
        simp only [map_zero, add_zero] at h2; exact realRooted_mul (realRooted_C _) h2
      have hlim_rr : RealRooted (X ^ d + X ^ f.natDegree) := by
        have hlim_deg : (X ^ d + X ^ f.natDegree : ℝ[X]).natDegree = d := by
          rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_X_pow]; omega), natDegree_X_pow]
        have hzpow := tendsto_nat_add_two_zpow
        refine realRooted_of_tendsto hdeg_ps hrr_ps hlim_deg fun j hj => ?_
        have heq : ∀ n : ℕ, (ps n).coeff j =
            ((X * f).coeff j / g.leadingCoeff) * ((n + 2 : ℝ)) ^ ((j : ℤ) - d) +
            (f.coeff j / f.leadingCoeff) * ((n + 2 : ℝ)) ^ ((j : ℤ) - f.natDegree) +
            (g.coeff j / g.leadingCoeff) * ((n + 2 : ℝ)) ^ ((j : ℤ) - d) := fun n => by
          set R : ℝ := n + 2; have hRpos : 0 < R := by positivity
          simp only [ps, coeff_C_mul, hcc]
          rw [show (C 1 * X + C ((g.leadingCoeff / f.leadingCoeff) * R ^ k)) * f + g =
              X * f + C ((g.leadingCoeff / f.leadingCoeff) * R ^ k) * f + g by simp; ring]
          simp only [coeff_add, coeff_C_mul]
          have halg : (1 / (g.leadingCoeff * R ^ d)) *
              (((X * f).coeff j + g.leadingCoeff / f.leadingCoeff * R ^ k * f.coeff j + g.coeff j) * R ^ j) =
              ((X * f).coeff j / g.leadingCoeff) * (R ^ (j : ℤ) / R ^ (d : ℤ)) +
              (f.coeff j / f.leadingCoeff) * (R ^ (k : ℤ) * R ^ (j : ℤ) / R ^ (d : ℤ)) +
              (g.coeff j / g.leadingCoeff) * (R ^ (j : ℤ) / R ^ (d : ℤ)) := by
            simp only [zpow_natCast]; field_simp [hlcg.ne', hlcf.ne', hRpos.ne']
          change (1 / (g.leadingCoeff * R ^ d)) *
              (((X * f).coeff j + g.leadingCoeff / f.leadingCoeff * R ^ k * f.coeff j + g.coeff j) * R ^ j) = _
          rw [halg, ← zpow_sub₀ hRpos.ne', ← zpow_add₀ hRpos.ne', ← zpow_sub₀ hRpos.ne',
              show (k : ℤ) + (j : ℤ) - (d : ℤ) = (j : ℤ) - (f.natDegree : ℤ) by omega]
        simp_rw [heq]
        have ht1 : Tendsto (fun n : ℕ => ((X * f).coeff j / g.leadingCoeff) * (n + 2 : ℝ) ^ ((j : ℤ) - d)) atTop (𝓝 0) := by
          by_cases hjd : j = d
          · subst hjd
            have h0 : (X * f).coeff d = 0 := by
              rw [show d = (d - 1) + 1 by omega, coeff_X_mul, coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < d - 1)]
            simp [h0, tendsto_const_nhds]
          · simpa using tendsto_const_nhds.mul (hzpow _ (by omega))
        have ht2 : Tendsto (fun n : ℕ => (f.coeff j / f.leadingCoeff) * (n + 2 : ℝ) ^ ((j : ℤ) - f.natDegree)) atTop (𝓝 (if j = f.natDegree then 1 else 0)) := by
          by_cases hjf : j = f.natDegree
          · subst hjf; rw [if_pos rfl, ← leadingCoeff]; simp [div_self hlcf.ne', tendsto_const_nhds]
          · by_cases hlt : j < f.natDegree
            · rw [if_neg hjf]; simpa using tendsto_const_nhds.mul (hzpow _ (by omega))
            · rw [if_neg hjf, coeff_eq_zero_of_natDegree_lt (by omega), zero_div]; simp [tendsto_const_nhds]
        have ht3 : Tendsto (fun n : ℕ => (g.coeff j / g.leadingCoeff) * (n + 2 : ℝ) ^ ((j : ℤ) - d)) atTop (𝓝 (if j = d then 1 else 0)) := by
          by_cases hjd : j = d
          · subst hjd; rw [if_pos rfl, ← leadingCoeff]; simp [div_self hlcg.ne', tendsto_const_nhds]
          · rw [if_neg hjd]; simpa using tendsto_const_nhds.mul (hzpow _ (by omega))
        rw [show (X ^ d + X ^ f.natDegree : ℝ[X]).coeff j = 0 + (if j = f.natDegree then 1 else 0) + (if j = d then 1 else 0) by
          simp [coeff_add, coeff_X_pow]; ring]
        exact (ht1.add ht2).add ht3
      have hfac : (X ^ d + X ^ f.natDegree : ℝ[X]) = X ^ f.natDegree * (X ^ k + 1) := by
        simp [mul_add, ← pow_add, show f.natDegree + k = d by omega]
      exact not_realRooted_zpow_add_one hk2 (realRooted_of_dvd hlim_rr (by
        intro h0; have := congrArg (coeff · d) h0; simp [coeff_add, coeff_X_pow, show d ≠ f.natDegree by omega] at this)
        ⟨X ^ f.natDegree, by rw [mul_comm, hfac]⟩)
    have hrf : RealRooted f := by rw [eq_C_of_natDegree_eq_zero (p := f) (by omega)]; exact realRooted_C _
    have hrg : RealRooted g := realRooted_of_natDegree_le_one (by omega : g.natDegree ≤ 1)
    refine ⟨hrf, hrg, Or.inr (Or.inr ⟨hlcf, hlcg, ?_⟩)⟩
    dsimp only
    simp only [sortedRoots_eq_nil_of_natDegree_zero (by omega : f.natDegree = 0), sortedRoots_length hrg hg0, List.length_nil]
    exact ⟨Nat.zero_le _, by omega, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | succ N ih =>
    intro f g hfd hnf hng hlin
    by_cases hf0 : f = 0
    · subst hf0; exact ⟨realRooted_zero, by simpa using hlin 1 1 zero_lt_one zero_lt_one, Or.inl rfl⟩
    by_cases hg0 : g = 0
    · subst hg0
      have h := hlin 1 1 zero_lt_one zero_lt_one; simp only [add_zero] at h
      exact ⟨realRooted_of_dvd h (mul_ne_zero (fun h0 => by have := congrArg (coeff · 1) h0; simp [coeff_add, coeff_one] at this) hf0)
        ⟨C 1 * X + C 1, by ring⟩, realRooted_zero, Or.inr (Or.inl rfl)⟩
    have hlcf := nonneg_lc_pos hnf hf0
    have hlcg := nonneg_lc_pos hng hg0
    -- Common factor X divides both f and g: peel it off keeping Nonnegative!
    by_cases hcom0 : f.eval 0 = 0 ∧ g.eval 0 = 0
    · set f' := f /ₘ X
      set g' := g /ₘ X
      have hfeq : X * f' = f := by simpa using (mul_divByMonic_eq_iff_isRoot (p := f) (a := 0)).mpr hcom0.1
      have hgeq : X * g' = g := by simpa using (mul_divByMonic_eq_iff_isRoot (p := g) (a := 0)).mpr hcom0.2
      have hf'0 : f' ≠ 0 := fun h0 => hf0 (by rw [h0, mul_zero] at hfeq; exact hfeq.symm)
      have hdf' : f'.natDegree + 1 = f.natDegree := by
        have := congrArg natDegree hfeq; rw [natDegree_mul X_ne_zero hf'0, natDegree_X] at this; omega
      have hlin' : ∀ a b : ℝ, 0 < a → 0 < b → RealRooted ((C a * X + C b) * f' + g') := fun a b ha hb => by
        have hP := hlin a b ha hb
        have hPeq : (C a * X + C b) * f + g = X * ((C a * X + C b) * f' + g') := by
          conv_lhs => rw [← hfeq, ← hgeq]
          ring
        have hP0 : (C a * X + C b) * f + g ≠ 0 := by
          intro h0; have := congrArg (eval 1) h0; simp only [eval_add, eval_mul, eval_C, eval_X, eval_zero] at this
          linarith [mul_pos (by linarith : 0 < a * 1 + b) (nonneg_eval_pos_of_pos hnf hf0 zero_lt_one),
            nonneg_eval_pos_of_pos hng hg0 zero_lt_one]
        have hP' : RealRooted (X * ((C a * X + C b) * f' + g')) := hPeq ▸ hP
        exact realRooted_of_dvd hP' (hPeq ▸ hP0) ⟨X, by ring⟩
      have hih := ih f' g' (by omega) (nonneg_div_X hnf hcom0.1) (nonneg_div_X hng hcom0.2) hlin'
      rw [← hfeq, ← hgeq]
      exact interleaves_mul_left realRooted_X (Or.inr (by rw [leadingCoeff_X]; exact zero_lt_one)) hih
    -- Degree bounds: f.natDegree ≤ g.natDegree ≤ f.natDegree + 1
    have hcc := coeff_comp_CR_X
    have hzpow := tendsto_nat_add_two_zpow
    have hdeg_le1 : f.natDegree ≤ g.natDegree := by
      by_contra hgt; push Not at hgt
      set k := f.natDegree + 1 - g.natDegree; have hk2 : 2 ≤ k := by omega
      set d := f.natDegree + 1
      let ps : ℕ → ℝ[X] := fun n =>
        let R : ℝ := n + 2
        let t : ℝ := (g.leadingCoeff / f.leadingCoeff) * R ^ (-(k : ℤ))
        C (1 / (g.leadingCoeff * R ^ g.natDegree)) * ((C t * X + C t) * f + g).comp (C R * X)
      have hdeg_ps : ∀ n, (ps n).natDegree = d := fun n => by
        set R : ℝ := n + 2; have hRpos : 0 < R := by positivity
        set t : ℝ := (g.leadingCoeff / f.leadingCoeff) * R ^ (-(k : ℤ)); have htpos : 0 < t := by positivity
        have h1 : ((C t * X + C t) * f).natDegree = d := by
          rw [natDegree_mul (fun h0 => by have := congrArg (coeff · 1) h0; simp [htpos.ne'] at this) hf0,
              linear_natDegree_eq_one htpos.ne']; omega
        have hCRX : (C R * X).natDegree = 1 := by simpa using linear_natDegree_eq_one (b := 0) hRpos.ne'
        rw [natDegree_C_mul (by positivity), natDegree_comp, hCRX, mul_one,
            natDegree_add_eq_left_of_natDegree_lt (by rw [h1]; omega), h1]
      have hrr_ps : ∀ n, RealRooted (ps n) := fun n => by
        set R : ℝ := n + 2; have hRpos : 0 < R := by positivity
        set t : ℝ := (g.leadingCoeff / f.leadingCoeff) * R ^ (-(k : ℤ)); have htpos : 0 < t := by positivity
        have h2 := realRooted_of_comp_linear (hlin t t htpos htpos) (a := R) (b := 0) hRpos.ne'
        simp only [map_zero, add_zero] at h2; exact realRooted_mul (realRooted_C _) h2
      have hlim_deg : (X ^ d + X ^ g.natDegree : ℝ[X]).natDegree = d := by
        rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_X_pow]; omega), natDegree_X_pow]
      have hlim_rr : RealRooted (X ^ d + X ^ g.natDegree) := by
        refine realRooted_of_tendsto hdeg_ps hrr_ps hlim_deg fun j hj => ?_
        have heq : ∀ n : ℕ, (ps n).coeff j =
            ((X * f + f).coeff j / f.leadingCoeff) * ((n + 2 : ℝ)) ^ ((j : ℤ) - d) +
            (g.coeff j / g.leadingCoeff) * ((n + 2 : ℝ)) ^ ((j : ℤ) - g.natDegree) := fun n => by
          set R : ℝ := n + 2; have hRpos : 0 < R := by positivity
          simp only [ps, coeff_C_mul, hcc, coeff_add]
          have hcf : ((C ((g.leadingCoeff / f.leadingCoeff) * R ^ (-(k : ℤ))) * X +
              C ((g.leadingCoeff / f.leadingCoeff) * R ^ (-(k : ℤ)))) * f).coeff j =
              ((g.leadingCoeff / f.leadingCoeff) * R ^ (-(k : ℤ))) * (X * f + f).coeff j := by
            rw [show (C ((g.leadingCoeff / f.leadingCoeff) * R ^ (-(k : ℤ))) * X +
                C ((g.leadingCoeff / f.leadingCoeff) * R ^ (-(k : ℤ)))) * f =
                C ((g.leadingCoeff / f.leadingCoeff) * R ^ (-(k : ℤ))) * (X * f + f) by ring, coeff_C_mul]
          rw [hcf]
          have halg : (1 / (g.leadingCoeff * R ^ g.natDegree)) *
              ((g.leadingCoeff / f.leadingCoeff * R ^ (-(k : ℤ)) * (X * f + f).coeff j + g.coeff j) * R ^ j) =
              ((X * f + f).coeff j / f.leadingCoeff) * (R ^ (-(k : ℤ)) * R ^ (j : ℤ) / R ^ (g.natDegree : ℤ)) +
              (g.coeff j / g.leadingCoeff) * (R ^ (j : ℤ) / R ^ (g.natDegree : ℤ)) := by
            simp only [zpow_natCast]; field_simp [hlcg.ne', hlcf.ne', hRpos.ne']
          change (1 / (g.leadingCoeff * R ^ g.natDegree)) *
              ((g.leadingCoeff / f.leadingCoeff * R ^ (-(k : ℤ)) * (X * f + f).coeff j + g.coeff j) * R ^ j) = _
          rw [halg, ← zpow_add₀ hRpos.ne', ← zpow_sub₀ hRpos.ne', ← zpow_sub₀ hRpos.ne',
              show -(k : ℤ) + (j : ℤ) - (g.natDegree : ℤ) = (j : ℤ) - (d : ℤ) by omega]
          simp only [coeff_add]
        simp_rw [heq]
        have ht1 : Tendsto (fun n : ℕ => ((X * f + f).coeff j / f.leadingCoeff) * (n + 2 : ℝ) ^ ((j : ℤ) - d)) atTop (𝓝 (if j = d then 1 else 0)) := by
          by_cases hjd : j = d
          · subst hjd
            have hlc_xf : (X * f + f).coeff d = f.leadingCoeff := by
              rw [coeff_add, coeff_X_mul, coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < d),
                  add_zero, ← leadingCoeff]
            simp [hlc_xf, div_self hlcf.ne', tendsto_const_nhds]
          · rw [if_neg hjd]; simpa using tendsto_const_nhds.mul (hzpow _ (by omega))
        have ht2 : Tendsto (fun n : ℕ => (g.coeff j / g.leadingCoeff) * (n + 2 : ℝ) ^ ((j : ℤ) - g.natDegree)) atTop (𝓝 (if j = g.natDegree then 1 else 0)) := by
          by_cases hjg : j = g.natDegree
          · subst hjg; rw [if_pos rfl, ← leadingCoeff]; simp [div_self hlcg.ne', tendsto_const_nhds]
          · by_cases hlt : j < g.natDegree
            · rw [if_neg hjg]; simpa using tendsto_const_nhds.mul (hzpow _ (by omega))
            · rw [if_neg hjg, coeff_eq_zero_of_natDegree_lt (by omega), zero_div]; simp [tendsto_const_nhds]
        rw [show (X ^ d + X ^ g.natDegree : ℝ[X]).coeff j = (if j = d then 1 else 0) + (if j = g.natDegree then 1 else 0) by
          simp [coeff_add, coeff_X_pow]]
        exact ht1.add ht2
      have hfac : (X ^ d + X ^ g.natDegree : ℝ[X]) = X ^ g.natDegree * (X ^ k + 1) := by
        simp [mul_add, ← pow_add, show g.natDegree + k = d by omega]
      exact not_realRooted_zpow_add_one hk2 (realRooted_of_dvd hlim_rr (by
        intro h0; have := congrArg (coeff · d) h0; simp [coeff_add, coeff_X_pow, show d ≠ g.natDegree by omega] at this)
        ⟨X ^ g.natDegree, by rw [mul_comm, hfac]⟩)
    have hdeg_le2 : g.natDegree ≤ f.natDegree + 1 := by
      by_contra hgt; push Not at hgt
      set k := g.natDegree - f.natDegree; have hk2 : 2 ≤ k := by omega
      set d := g.natDegree
      let ps : ℕ → ℝ[X] := fun n =>
        let R : ℝ := n + 2
        let b : ℝ := (g.leadingCoeff / f.leadingCoeff) * R ^ k
        C (1 / (g.leadingCoeff * R ^ d)) * ((C 1 * X + C b) * f + g).comp (C R * X)
      have hdeg_ps : ∀ n, (ps n).natDegree = d := fun n => by
        set R : ℝ := n + 2; have hRpos : 0 < R := by positivity
        set b : ℝ := (g.leadingCoeff / f.leadingCoeff) * R ^ k
        have hd_lin : ((C 1 * X + C b) * f).natDegree < d :=
          lt_of_le_of_lt natDegree_mul_le (by
            have : (C 1 * X + C b).natDegree ≤ 1 := le_trans (natDegree_add_le _ _) (max_le (le_trans (natDegree_C_mul_le _ _) natDegree_X_le) (by simp))
            omega)
        have hCRX : (C R * X).natDegree = 1 := by simpa using linear_natDegree_eq_one (b := 0) hRpos.ne'
        rw [natDegree_C_mul (by positivity), natDegree_comp, hCRX, mul_one,
            natDegree_add_eq_right_of_natDegree_lt hd_lin]
      have hrr_ps : ∀ n, RealRooted (ps n) := fun n => by
        set R : ℝ := n + 2; have hRpos : 0 < R := by positivity
        have h2 := realRooted_of_comp_linear (hlin 1 ((g.leadingCoeff / f.leadingCoeff) * R ^ k) zero_lt_one (by positivity))
          (a := R) (b := 0) hRpos.ne'
        simp only [map_zero, add_zero] at h2; exact realRooted_mul (realRooted_C _) h2
      have hlim_deg : (X ^ d + X ^ f.natDegree : ℝ[X]).natDegree = d := by
        rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_X_pow]; omega), natDegree_X_pow]
      have hlim_rr : RealRooted (X ^ d + X ^ f.natDegree) := by
        refine realRooted_of_tendsto hdeg_ps hrr_ps hlim_deg fun j hj => ?_
        have heq : ∀ n : ℕ, (ps n).coeff j =
            ((X * f).coeff j / g.leadingCoeff) * ((n + 2 : ℝ)) ^ ((j : ℤ) - d) +
            (f.coeff j / f.leadingCoeff) * ((n + 2 : ℝ)) ^ ((j : ℤ) - f.natDegree) +
            (g.coeff j / g.leadingCoeff) * ((n + 2 : ℝ)) ^ ((j : ℤ) - d) := fun n => by
          set R : ℝ := n + 2; have hRpos : 0 < R := by positivity
          simp only [ps, coeff_C_mul, hcc]
          rw [show (C 1 * X + C ((g.leadingCoeff / f.leadingCoeff) * R ^ k)) * f + g =
              X * f + C ((g.leadingCoeff / f.leadingCoeff) * R ^ k) * f + g by simp; ring]
          simp only [coeff_add, coeff_C_mul]
          have halg : (1 / (g.leadingCoeff * R ^ d)) *
              (((X * f).coeff j + g.leadingCoeff / f.leadingCoeff * R ^ k * f.coeff j + g.coeff j) * R ^ j) =
              ((X * f).coeff j / g.leadingCoeff) * (R ^ (j : ℤ) / R ^ (d : ℤ)) +
              (f.coeff j / f.leadingCoeff) * (R ^ (k : ℤ) * R ^ (j : ℤ) / R ^ (d : ℤ)) +
              (g.coeff j / g.leadingCoeff) * (R ^ (j : ℤ) / R ^ (d : ℤ)) := by
            simp only [zpow_natCast]; field_simp [hlcg.ne', hlcf.ne', hRpos.ne']
          change (1 / (g.leadingCoeff * R ^ d)) *
              (((X * f).coeff j + g.leadingCoeff / f.leadingCoeff * R ^ k * f.coeff j + g.coeff j) * R ^ j) = _
          rw [halg, ← zpow_sub₀ hRpos.ne', ← zpow_add₀ hRpos.ne', ← zpow_sub₀ hRpos.ne',
              show (k : ℤ) + (j : ℤ) - (d : ℤ) = (j : ℤ) - (f.natDegree : ℤ) by omega]
        simp_rw [heq]
        have ht1 : Tendsto (fun n : ℕ => ((X * f).coeff j / g.leadingCoeff) * (n + 2 : ℝ) ^ ((j : ℤ) - d)) atTop (𝓝 0) := by
          by_cases hjd : j = d
          · subst hjd
            have h0 : (X * f).coeff d = 0 := by
              rw [show d = (d - 1) + 1 by omega, coeff_X_mul, coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < d - 1)]
            simp [h0, tendsto_const_nhds]
          · simpa using tendsto_const_nhds.mul (hzpow _ (by omega))
        have ht2 : Tendsto (fun n : ℕ => (f.coeff j / f.leadingCoeff) * (n + 2 : ℝ) ^ ((j : ℤ) - f.natDegree)) atTop (𝓝 (if j = f.natDegree then 1 else 0)) := by
          by_cases hjf : j = f.natDegree
          · subst hjf; rw [if_pos rfl, ← leadingCoeff]; simp [div_self hlcf.ne', tendsto_const_nhds]
          · by_cases hlt : j < f.natDegree
            · rw [if_neg hjf]; simpa using tendsto_const_nhds.mul (hzpow _ (by omega))
            · rw [if_neg hjf, coeff_eq_zero_of_natDegree_lt (by omega), zero_div]; simp [tendsto_const_nhds]
        have ht3 : Tendsto (fun n : ℕ => (g.coeff j / g.leadingCoeff) * (n + 2 : ℝ) ^ ((j : ℤ) - d)) atTop (𝓝 (if j = d then 1 else 0)) := by
          by_cases hjd : j = d
          · subst hjd; rw [if_pos rfl, ← leadingCoeff]; simp [div_self hlcg.ne', tendsto_const_nhds]
          · rw [if_neg hjd]; simpa using tendsto_const_nhds.mul (hzpow _ (by omega))
        rw [show (X ^ d + X ^ f.natDegree : ℝ[X]).coeff j = 0 + (if j = f.natDegree then 1 else 0) + (if j = d then 1 else 0) by
          simp [coeff_add, coeff_X_pow]; ring]
        exact (ht1.add ht2).add ht3
      have hfac : (X ^ d + X ^ f.natDegree : ℝ[X]) = X ^ f.natDegree * (X ^ k + 1) := by
        simp [mul_add, ← pow_add, show f.natDegree + k = d by omega]
      exact not_realRooted_zpow_add_one hk2 (realRooted_of_dvd hlim_rr (by
        intro h0; have := congrArg (coeff · d) h0; simp [coeff_add, coeff_X_pow, show d ≠ f.natDegree by omega] at this)
        ⟨X ^ f.natDegree, by rw [mul_comm, hfac]⟩)
    -- Prove f is real-rooted via (X + 1) * f + g / (n + 1) → (X + 1) * f
    have hrf : RealRooted f := by
      let ps : ℕ → ℝ[X] := fun n => (X + 1) * f + C (1 / (n + 1 : ℝ)) * g
      have hx1_ne : (X + 1 : ℝ[X]) ≠ 0 := fun h0 => by have := congrArg (coeff · 1) h0; simp [coeff_add, coeff_one] at this
      have hx1_deg : (X + 1 : ℝ[X]).natDegree = 1 := by simpa using linear_natDegree_eq_one (a := 1) (b := 1) one_ne_zero
      have hx1_lc : (X + 1 : ℝ[X]).leadingCoeff = 1 := by simpa using linear_leadingCoeff (a := 1) (b := 1) one_ne_zero
      have hxf_deg : ((X + 1) * f).natDegree = f.natDegree + 1 := by
        rw [natDegree_mul hx1_ne hf0, hx1_deg]; omega
      have hdeg_ps : ∀ n, (ps n).natDegree = f.natDegree + 1 := fun n => by
        have hlc_ps : 0 < (ps n).coeff (f.natDegree + 1) := by
          simp only [ps, coeff_add, coeff_C_mul]
          have h1 : ((X + 1) * f).coeff (f.natDegree + 1) = f.leadingCoeff := by
            rw [← hxf_deg, ← leadingCoeff, leadingCoeff_mul, hx1_lc, one_mul]
          rw [h1]
          linarith [mul_nonneg (show 0 ≤ 1 / ((n : ℝ) + 1) by positivity) (hng (f.natDegree + 1))]
        refine le_antisymm (le_trans (natDegree_add_le _ _) (max_le (le_of_eq hxf_deg) (le_trans (natDegree_C_mul_le _ _) hdeg_le2)))
          (le_natDegree_of_ne_zero hlc_ps.ne')
      have hrr_ps : ∀ n, RealRooted (ps n) := fun n => by
        have ht : 0 < (n + 1 : ℝ) := by positivity
        have htinv : C (1 / ((n : ℝ) + 1)) * C ((n : ℝ) + 1) = (1 : ℝ[X]) := by
          rw [← map_mul, one_div_mul_cancel ht.ne', map_one]
        have heq : ps n = C (1 / (n + 1 : ℝ)) * ((C (n + 1 : ℝ) * X + C (n + 1 : ℝ)) * f + g) := by
          have hmul : C (1 / ((n : ℝ) + 1)) * (C ((n : ℝ) + 1) * X + C ((n : ℝ) + 1)) = X + 1 := by
            rw [mul_add, ← mul_assoc, htinv, one_mul]
          calc ps n = (X + 1) * f + C (1 / ((n : ℝ) + 1)) * g := rfl
            _ = (C (1 / ((n : ℝ) + 1)) * (C ((n : ℝ) + 1) * X + C ((n : ℝ) + 1))) * f + C (1 / ((n : ℝ) + 1)) * g := by rw [hmul]
            _ = C (1 / ((n : ℝ) + 1)) * ((C ((n : ℝ) + 1) * X + C ((n : ℝ) + 1)) * f + g) := by ring
        rw [heq]; exact realRooted_mul (realRooted_C _) (hlin _ _ ht ht)
      have hxf_rr := realRooted_of_tendsto hdeg_ps hrr_ps hxf_deg fun j _ => by
        simp only [ps, coeff_add, coeff_C_mul]
        have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa using (tendsto_const_nhds (x := ((X + 1) * f).coeff j)).add (h1.mul_const (g.coeff j))
      exact realRooted_of_dvd hxf_rr (mul_ne_zero hx1_ne hf0) ⟨X + 1, by ring⟩
    -- Prove f.eval 0 ≠ 0 (since ¬ (f.eval 0 = 0 ∧ g.eval 0 = 0))
    have hf_ne0 : f.eval 0 ≠ 0 := by
      intro hf_z
      have hg_pos : 0 < g.eval 0 := by
        have hne : g.eval 0 ≠ 0 := fun hgz => hcom0 ⟨hf_z, hgz⟩
        rw [← coeff_zero_eq_eval_zero] at hne ⊢
        exact lt_of_le_of_ne (hng 0) (Ne.symm hne)
      set m := f.rootMultiplicity 0
      have hm_pos : 1 ≤ m := (le_rootMultiplicity_iff hf0).mpr (by simpa using dvd_iff_isRoot.mpr hf_z)
      obtain ⟨q, hfq⟩ := show X ^ m ∣ f by simpa using pow_rootMultiplicity_dvd f 0
      have hq_pos : 0 < q.eval 0 := by
        have hq_ne : q.eval 0 ≠ 0 := fun h0 => by
          obtain ⟨q', hq'⟩ := dvd_iff_isRoot.mpr h0
          have := (le_rootMultiplicity_iff (a := 0) hf0).mpr ⟨q', by rw [hfq, hq', pow_succ]; simp only [map_zero, sub_zero]; ring⟩
          omega
        have hq_nn : Nonnegative q := fun j => by
          have := congrArg (coeff · (j + m)) hfq
          rw [coeff_X_pow_mul] at this; rw [← this]; exact hnf (j + m)
        rw [← coeff_zero_eq_eval_zero] at hq_ne ⊢; exact lt_of_le_of_ne (hq_nn 0) (Ne.symm hq_ne)
      by_cases hm1 : m = 1
      · -- P_t = (C t * X + C 1) * f + g at x = 0 violates laguerre_ineq as t → ∞
        have hfq1 : f = X * q := by simpa [hm1] using hfq
        have hf'_0 : f.derivative.eval 0 = q.eval 0 := by
          rw [hfq1, derivative_mul, derivative_X, one_mul]; simp
        set t : ℝ := max 1 (((f.derivative.eval 0 + g.derivative.eval 0) ^ 2 -
          g.eval 0 * (f.derivative.derivative.eval 0 + g.derivative.derivative.eval 0)) /
          (2 * g.eval 0 * q.eval 0) + 1)
        have ht : 0 < t := by positivity
        set P := (C t * X + C 1) * f + g
        have hlag := laguerre_ineq (hlin t 1 ht zero_lt_one) 0
        have hP0 : P.eval 0 = g.eval 0 := by simp [P, hf_z]
        have hP1 : P.derivative.eval 0 = f.derivative.eval 0 + g.derivative.eval 0 := by
          simp [P, derivative_add, derivative_mul, hf_z]
        have hP2 : P.derivative.derivative.eval 0 =
            2 * t * q.eval 0 + f.derivative.derivative.eval 0 + g.derivative.derivative.eval 0 := by
          have hd1 : P.derivative = C t * f + (C t * X + C 1) * f.derivative + g.derivative := by
            simp [P, derivative_add, derivative_mul]
          rw [hd1]; simp [derivative_add, derivative_mul, hf'_0]; ring
        rw [hP0, hP1, hP2] at hlag
        have h2p : 0 < 2 * g.eval 0 * q.eval 0 := by positivity
        have hlt := (div_lt_iff₀ h2p).mp (show ((f.derivative.eval 0 + g.derivative.eval 0) ^ 2 -
          g.eval 0 * (f.derivative.derivative.eval 0 + g.derivative.derivative.eval 0)) /
          (2 * g.eval 0 * q.eval 0) < t from lt_of_lt_of_le (lt_add_one _) (le_max_right (1 : ℝ) _))
        nlinarith
      · by_cases hm2 : m = 2
        · -- P_t = (X + C t) * f + g at x = 0 violates laguerre_ineq as t → ∞
          have hfq2 : f = X ^ 2 * q := by simpa [hm2] using hfq
          have hf'_0 : f.derivative.eval 0 = 0 := by
            rw [hfq2, derivative_mul, derivative_pow, derivative_X, mul_one]; simp
          have hf''_0 : f.derivative.derivative.eval 0 = 2 * q.eval 0 := by
            have hd1 : f.derivative = 2 * X * q + X ^ 2 * q.derivative := by
              rw [hfq2, derivative_mul, derivative_pow, derivative_X, mul_one]; simp [map_ofNat]
            rw [hd1]; simp [derivative_add, derivative_mul, derivative_pow]
          set t : ℝ := max 1 (((g.derivative.eval 0) ^ 2 - g.eval 0 * g.derivative.derivative.eval 0) /
            (2 * g.eval 0 * q.eval 0) + 1)
          have ht : 0 < t := by positivity
          set P := (C 1 * X + C t) * f + g
          have hlag := laguerre_ineq (hlin 1 t zero_lt_one ht) 0
          have hP0 : P.eval 0 = g.eval 0 := by simp [P, hf_z]
          have hP1 : P.derivative.eval 0 = g.derivative.eval 0 := by
            simp [P, derivative_add, derivative_mul, hf_z, hf'_0]
          have hP2 : P.derivative.derivative.eval 0 =
              2 * t * q.eval 0 + g.derivative.derivative.eval 0 := by
            have hd1 : P.derivative = f + (X + C t) * f.derivative + g.derivative := by
              simp [P, derivative_add, derivative_mul]
            rw [hd1]; simp [derivative_add, derivative_mul, hf'_0, hf''_0]; ring
          rw [hP0, hP1, hP2] at hlag
          have h2p : 0 < 2 * g.eval 0 * q.eval 0 := by positivity
          have hlt := (div_lt_iff₀ h2p).mp (show ((g.derivative.eval 0) ^ 2 - g.eval 0 * g.derivative.derivative.eval 0) /
            (2 * g.eval 0 * q.eval 0) < t from lt_of_lt_of_le (lt_add_one _) (le_max_right (1 : ℝ) _))
          nlinarith
        · exact no_mult_root_zero_ge3 hf0 hg0 hnf hng (by omega) rfl hg_pos.ne' hdeg_le2 hlin
    -- All roots of f are strictly negative!
    have hneg : ∀ r : ℝ, f.eval r = 0 → r < 0 := fun r hr =>
      lt_of_le_of_ne (nonneg_root_nonpos hnf hf0 hr) fun h0 => hf_ne0 (h0 ▸ hr)
    exact interleaves_of_neg_roots f.natDegree f g le_rfl hf0 hg0 hlcf hlcg hrf hdeg_le1 hdeg_le2 hneg hlin

private lemma lemma84 (f g : ℝ[X]) (hnf : Nonnegative f) (hng : Nonnegative g) :
    Interleaves f g ↔ ∀ a b : ℝ, 0 < a → 0 < b → RealRooted ((C a * X + C b) * f + g) :=
  ⟨fun h _ _ ha hb => interleaves_imp_linear_realRooted hnf hng h ha hb,
   linear_realRooted_imp_interleaves f.natDegree f g le_rfl hnf hng⟩

/-! ### Part 7: Theorem 8.5, All-Iterate Theorem, Corollary 8.6, Corollary 8.7 -/

private lemma branden_iff_of_two_le {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ[X])
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (∀ v : Fin n → ℝ[X], Interlacing v → Interlacing (G.mulVec v)) ↔ BrandenCriterion G := by
  constructor
  · intro hpres
    have hnn_G : ∀ (k : Fin m) (i : Fin n), Nonnegative (G k i) := fun k i => by
      let ei : Fin n → ℝ[X] := fun r => if r = i then 1 else 0
      have hei : Interlacing ei := by
        refine ⟨fun r => ?_, fun r s _ => ?_⟩
        · dsimp only [ei]; split_ifs
          · exact ⟨nonneg_C zero_le_one, realRooted_C 1⟩
          · exact ⟨nonneg_zero, realRooted_zero⟩
        · dsimp only [ei]; split_ifs
          · exact interleaves_refl_of_nonneg (nonneg_C zero_le_one) (realRooted_C 1)
          · exact ⟨realRooted_C 1, realRooted_zero, Or.inr (Or.inl rfl)⟩
          · exact ⟨realRooted_zero, realRooted_C 1, Or.inl rfl⟩
          · exact ⟨realRooted_zero, realRooted_zero, Or.inl rfl⟩
      simpa [Matrix.mulVec, dotProduct, ei] using ((hpres ei hei).1 k).1
    refine ⟨hnn_G, fun k l i j hkl hij a b ha hb => ?_⟩
    have hnn_lhs : Nonnegative ((C a * X + C b) * G k j + G l j) :=
      nonneg_add (nonneg_mul (nonneg_add (nonneg_mul (nonneg_C ha.le) nonneg_X) (nonneg_C hb.le)) (hnn_G k j)) (hnn_G l j)
    have hnn_rhs : Nonnegative ((C a * X + C b) * G k i + G l i) :=
      nonneg_add (nonneg_mul (nonneg_add (nonneg_mul (nonneg_C ha.le) nonneg_X) (nonneg_C hb.le)) (hnn_G k i)) (hnn_G l i)
    rw [lemma84 _ _ hnn_lhs hnn_rhs]
    intro c d hc hd
    let v : Fin n → ℝ[X] := fun r =>
      if r = i then 1 else if r = j then C c * X + C d else 0
    have hv_nn : ∀ r, Nonnegative (v r) := fun r => by
      dsimp only [v]; split_ifs
      · exact nonneg_C zero_le_one
      · exact nonneg_add (nonneg_mul (nonneg_C hc.le) nonneg_X) (nonneg_C hd.le)
      · exact nonneg_zero
    have hv_rr : ∀ r, RealRooted (v r) := fun r => by
      dsimp only [v]; split_ifs
      · exact realRooted_C 1
      · exact realRooted_linear c d
      · exact realRooted_zero
    have hv_int : Interlacing v := by
      refine ⟨fun r => ⟨hv_nn r, hv_rr r⟩, fun r s hrs => ?_⟩
      have h1j : Interleaves 1 (C c * X + C d) := by
        rw [lemma84 1 _ (nonneg_C zero_le_one) (nonneg_add (nonneg_mul (nonneg_C hc.le) nonneg_X) (nonneg_C hd.le))]
        intro e f he hf
        rw [show (C e * X + C f) * 1 + (C c * X + C d) = C (e + c) * X + C (f + d) by simp [map_add]; ring]
        exact realRooted_linear (e + c) (f + d)
      dsimp only [v]
      by_cases hri : r = i
      · subst hri; rw [if_pos rfl, if_neg (ne_of_gt hrs)]
        by_cases hsj : s = j
        · rw [if_pos hsj]; exact h1j
        · rw [if_neg hsj]; exact ⟨realRooted_C 1, realRooted_zero, Or.inr (Or.inl rfl)⟩
      · rw [if_neg hri]
        by_cases hrj : r = j
        · subst hrj; rw [if_pos rfl, if_neg (by intro h; subst h; exact absurd hrs (not_lt_of_gt hij)),
            if_neg (ne_of_gt hrs)]
          exact ⟨realRooted_linear c d, realRooted_zero, Or.inr (Or.inl rfl)⟩
        · rw [if_neg hrj]; exact ⟨realRooted_zero, hv_rr s, Or.inl rfl⟩
    have hGv := hpres v hv_int
    have hval : ∀ r : Fin m, (G.mulVec v) r = G r i + (C c * X + C d) * G r j := fun r => by
      simp only [Matrix.mulVec, dotProduct, v]
      calc ∑ s : Fin n, G r s * (if s = i then 1 else if s = j then C c * X + C d else 0)
          = ∑ s : Fin n, ((if s = i then G r s else 0) + (if s = j then G r s * (C c * X + C d) else 0)) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases hsi : s = i
            · subst hsi; simp [ne_of_lt hij]
            · by_cases hsj : s = j
              · subst hsj; simp [hsi]
              · simp [hsi, hsj]
        _ = G r i + G r j * (C c * X + C d) := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp
        _ = G r i + (C c * X + C d) * G r j := by ring
    have hrr := (lemma84 _ _ (hGv.1 k).1 (hGv.1 l).1).mp (hGv.2 k l hkl) a b ha hb
    rw [hval k, hval l] at hrr
    convert hrr using 1; ring
  · rintro ⟨hnn_G, hcrit⟩ v hv
    have hnn_Gv : ∀ k : Fin m, Nonnegative ((G.mulVec v) k) := fun k =>
      nonneg_sum Finset.univ (fun i => G k i * v i) fun i _ => nonneg_mul (hnn_G k i) (hv.1 i).1
    have hpair_rr : ∀ (k l : Fin m), k < l → ∀ a b : ℝ, 0 < a → 0 < b →
        RealRooted ((C a * X + C b) * (G.mulVec v) k + (G.mulVec v) l) := by
      intro k l hkl a b ha hb
      let h : Fin n → ℝ[X] := fun i => (C a * X + C b) * G k i.rev + G l i.rev
      have hh_nn : ∀ i : Fin n, Nonnegative (h i) := fun i =>
        nonneg_add (nonneg_mul (nonneg_add (nonneg_mul (nonneg_C ha.le) nonneg_X) (nonneg_C hb.le))
          (hnn_G k i.rev)) (hnn_G l i.rev)
      have hh_int : ∀ i j : Fin n, i < j → Interleaves (h i) (h j) := fun i j hij =>
        hcrit k l j.rev i.rev hkl (Fin.rev_lt_rev.mpr hij) a b ha hb
      have hh_rr : ∀ i : Fin n, RealRooted (h i) := fun i => by
        by_cases hi : i.1 + 1 < n
        · exact (hh_int i ⟨i.1 + 1, hi⟩ (by show i.1 < i.1 + 1; omega)).1
        · exact (hh_int ⟨0, by omega⟩ i (by show 0 < i.1; omega)).2.1
      have hsum_eq : (C a * X + C b) * (G.mulVec v) k + (G.mulVec v) l =
          ∑ i : Fin n, v i * h i.rev := by
        simp only [Matrix.mulVec, dotProduct, h, Fin.rev_rev, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq]
      exact interleaving_dot_realRooted hv ⟨fun i => ⟨hh_nn i, hh_rr i⟩, hh_int⟩
    refine ⟨fun k => ⟨hnn_Gv k, ?_⟩, fun k l hkl =>
      (lemma84 _ _ (hnn_Gv k) (hnn_Gv l)).mpr (hpair_rr k l hkl)⟩
    by_cases hk : k.1 + 1 < m
    · exact ((lemma84 _ _ (hnn_Gv k) (hnn_Gv ⟨k.1 + 1, hk⟩)).mpr
        (hpair_rr k ⟨k.1 + 1, hk⟩ (by show k.1 < k.1 + 1; omega))).1
    · exact ((lemma84 _ _ (hnn_Gv ⟨0, by omega⟩) (hnn_Gv k)).mpr
        (hpair_rr ⟨0, by omega⟩ k (by show 0 < k.1; omega))).2.1

private lemma interleaves_linear_real {a b u v c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Interleaves ((C a * X + C b) * C u + C v) ((C a * X + C b) * C c + C d) ↔
      0 ≤ c * v - u * d := by
  have hlin_rr : ∀ (p q : ℝ), 0 ≤ p → 0 ≤ q → RealRooted ((C a * X + C b) * C p + C q) := fun p q _ _ => by
    rw [show (C a * X + C b) * C p + C q = C (a * p) * X + C (b * p + q) by simp [map_add, map_mul]; ring]
    exact realRooted_linear _ _
  have hlin_sr : ∀ (p q : ℝ), 0 < p →
      sortedRoots ((C a * X + C b) * C p + C q) = [-(b * p + q) / (a * p)] := fun p q hp => by
    apply sortedRoots_eq_of_eq_prod (c := a * p) (by positivity) (by simp)
    rw [show (C a * X + C b) * C p + C q = C (a * p) * X + C (b * p + q) by simp [map_add, map_mul]; ring]
    simp only [List.map_singleton, List.prod_singleton, mul_sub, ← C_mul]
    have : (a * p) * (-(b * p + q) / (a * p)) = -(b * p + q) := by field_simp [ha.ne', hp.ne']
    rw [this, map_neg, sub_neg_eq_add]
  have hlin_lc : ∀ (p q : ℝ), 0 < p → ((C a * X + C b) * C p + C q).leadingCoeff = a * p := fun p q hp => by
    rw [show (C a * X + C b) * C p + C q = C (a * p) * X + C (b * p + q) by simp [map_add, map_mul]; ring]
    exact linear_leadingCoeff (mul_pos ha hp).ne'
  by_cases hu0 : u = 0
  · subst hu0; simp only [map_zero, mul_zero, zero_add]
    by_cases hv0 : v = 0
    · subst hv0; simp [Interleaves, hlin_rr c d hc hd, realRooted_zero]
    · have hvp : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
      by_cases hc0 : c = 0
      · subst hc0; simp only [map_zero, mul_zero, zero_add, zero_mul, sub_zero, le_refl, iff_true]
        by_cases hd0 : d = 0
        · subst hd0; simp [Interleaves, realRooted_C, realRooted_zero]
        · have hdp : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
          exact ⟨realRooted_C v, realRooted_C d, Or.inr (Or.inr ⟨by simp [hvp], by simp [hdp], by
            simp [sortedRoots_eq_nil_of_natDegree_zero (natDegree_C v),
              sortedRoots_eq_nil_of_natDegree_zero (natDegree_C d)]⟩)⟩
      · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        simp only [show 0 ≤ c * v - 0 * d by nlinarith, iff_true]
        exact ⟨realRooted_C v, hlin_rr c d hc hd, Or.inr (Or.inr ⟨by simp [hvp], by rw [hlin_lc c d hcp]; positivity, by
          simp [sortedRoots_eq_nil_of_natDegree_zero (natDegree_C v), hlin_sr c d hcp]⟩)⟩
  · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    by_cases hc0 : c = 0
    · subst hc0; simp only [map_zero, mul_zero, zero_add, zero_mul, zero_sub]
      by_cases hd0 : d = 0
      · subst hd0; simp [Interleaves, hlin_rr u v hu hv, realRooted_zero]
      · have hdp : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
        have hneg : ¬ (0 ≤ -(u * d)) := by nlinarith
        simp only [hneg, iff_false]
        rintro ⟨_, _, h1 | h2 | ⟨_, _, hlen, _, _, _⟩⟩
        · have h0 := congrArg leadingCoeff h1; rw [hlin_lc u v hup, leadingCoeff_zero] at h0; linarith [mul_pos ha hup]
        · simp [hd0] at h2
        · rw [hlin_sr u v hup, sortedRoots_eq_nil_of_natDegree_zero (natDegree_C d)] at hlen; simp at hlen
    · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      constructor
      · rintro ⟨_, _, h1 | h2 | ⟨_, _, _, _, hle1, _⟩⟩
        · have h0 := congrArg leadingCoeff h1; rw [hlin_lc u v hup, leadingCoeff_zero] at h0; linarith [mul_pos ha hup]
        · have h0 := congrArg leadingCoeff h2; rw [hlin_lc c d hcp, leadingCoeff_zero] at h0; linarith [mul_pos ha hcp]
        · rw [hlin_sr u v hup, hlin_sr c d hcp] at hle1
          have h := hle1 0 (by simp) (by simp); simp only [List.getElem_singleton] at h
          have : -(b * u + v) * (a * c) ≤ -(b * c + d) * (a * u) := by
            have := (div_le_div_iff₀ (mul_pos ha hup) (mul_pos ha hcp)).mp h; linarith
          nlinarith
      · intro hdet
        refine ⟨hlin_rr u v hu hv, hlin_rr c d hc hd,
          Or.inr (Or.inr ⟨by rw [hlin_lc u v hup]; positivity, by rw [hlin_lc c d hcp]; positivity, ?_⟩)⟩
        rw [hlin_sr u v hup, hlin_sr c d hcp]
        refine ⟨by simp, by simp, fun k hk1 _ => ?_, fun k hk1 hk2 => by simp at hk2⟩
        have hk0 : k = 0 := by simp at hk1; omega
        subst hk0; simp only [List.getElem_singleton]
        exact (div_le_div_iff₀ (mul_pos ha hup) (mul_pos ha hcp)).mpr (by nlinarith)

private lemma tp2_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ v : Fin n → ℝ[X], Interlacing v → Interlacing ((A.map C).mulVec v)) ↔ IsTP2 A := by
  by_cases hm : 2 ≤ m
  · by_cases hn : 2 ≤ n
    · rw [branden_iff_of_two_le _ hm hn]
      constructor
      · rintro ⟨hnn, hcrit⟩
        refine ⟨fun k i => by have := hnn k i 0; simpa using this, fun k l i j hkl hij => ?_⟩
        exact (interleaves_linear_real zero_lt_one zero_lt_one (by simpa using hnn k j 0)
          (by simpa using hnn l j 0) (by simpa using hnn k i 0) (by simpa using hnn l i 0)).mp
          (by simpa using hcrit k l i j hkl hij 1 1 zero_lt_one zero_lt_one)
      · rintro ⟨hnn, hdet⟩
        refine ⟨fun k i => by simpa using nonneg_C (hnn k i), fun k l i j hkl hij a b ha hb => ?_⟩
        simpa using (interleaves_linear_real ha hb (hnn k j) (hnn l j) (hnn k i) (hnn l i)).mpr
          (hdet k l i j hkl hij)
    · -- n ≤ 1
      have hdet_vac : ∀ (k l : Fin m) (i j : Fin n), k < l → i < j → 0 ≤ A k i * A l j - A k j * A l i :=
        fun _ _ i j _ hij => absurd (show i.1 < j.1 from hij) (by omega)
      constructor
      · intro hpres
        refine ⟨fun k i => ?_, hdet_vac⟩
        let v : Fin n → ℝ[X] := fun _ => 1
        have hv : Interlacing v := ⟨fun _ => ⟨nonneg_C zero_le_one, realRooted_C 1⟩,
          fun _ _ _ => interleaves_refl_of_nonneg (nonneg_C zero_le_one) (realRooted_C 1)⟩
        have h := ((hpres v hv).1 k).1 0
        have hi0 : n = 1 := by have := i.2; omega
        subst hi0; have hieq : i = 0 := Fin.ext (by omega); subst hieq
        simpa [Matrix.mulVec, dotProduct, v] using h
      · rintro ⟨hnn, _⟩ v hv
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exact ⟨fun _ => by simp [Matrix.mulVec, dotProduct, nonneg_zero, realRooted_zero],
            fun _ _ _ => by simp [Matrix.mulVec, dotProduct, Interleaves, realRooted_zero]⟩
        · have hn1 : n = 1 := by omega
          subst hn1
          refine ⟨fun k => ?_, fun k l hkl => ?_⟩
          · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply]
            exact ⟨nonneg_mul (nonneg_C (hnn k 0)) (hv.1 0).1, realRooted_mul (realRooted_C _) (hv.1 0).2⟩
          · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply]
            have h0 := (hv.1 0).1; have hr0 := (hv.1 0).2
            refine ⟨realRooted_mul (realRooted_C _) hr0, realRooted_mul (realRooted_C _) hr0, ?_⟩
            by_cases hv0 : v 0 = 0
            · left; simp [hv0]
            · by_cases hak : A k 0 = 0
              · left; simp [hak]
              · by_cases hal : A l 0 = 0
                · right; left; simp [hal]
                · right; right
                  have hlcv := nonneg_lc_pos h0 hv0
                  have hkp : 0 < A k 0 := lt_of_le_of_ne (hnn k 0) (Ne.symm hak)
                  have hlp : 0 < A l 0 := lt_of_le_of_ne (hnn l 0) (Ne.symm hal)
                  refine ⟨by rw [leadingCoeff_C_mul' (A k 0) _]; positivity,
                          by rw [leadingCoeff_C_mul' (A l 0) _]; positivity, ?_⟩
                  have hs1 : sortedRoots (C (A k 0) * v 0) = sortedRoots (v 0) := by unfold sortedRoots; rw [roots_C_mul _ hak]
                  have hs2 : sortedRoots (C (A l 0) * v 0) = sortedRoots (v 0) := by unfold sortedRoots; rw [roots_C_mul _ hal]
                  rw [hs1, hs2]; exact listInterleaves_refl _ (sortedRoots_pairwise _)
  · -- m ≤ 1
    have hdet_vac : ∀ (k l : Fin m) (i j : Fin n), k < l → i < j → 0 ≤ A k i * A l j - A k j * A l i :=
      fun k l _ _ hkl _ => absurd (show k.1 < l.1 from hkl) (by omega)
    constructor
    · intro hpres
      refine ⟨fun k i => ?_, hdet_vac⟩
      let ei : Fin n → ℝ[X] := fun r => if r = i then 1 else 0
      have hei : Interlacing ei :=
        ⟨fun r => by
          dsimp only [ei]; split_ifs
          · exact ⟨nonneg_C zero_le_one, realRooted_C 1⟩
          · exact ⟨nonneg_zero, realRooted_zero⟩,
         fun r s _ => by
          dsimp only [ei]; split_ifs
          · exact interleaves_refl_of_nonneg (nonneg_C zero_le_one) (realRooted_C 1)
          · exact ⟨realRooted_C 1, realRooted_zero, Or.inr (Or.inl rfl)⟩
          · exact ⟨realRooted_zero, realRooted_C 1, Or.inl rfl⟩
          · exact ⟨realRooted_zero, realRooted_zero, Or.inl rfl⟩⟩
      simpa [Matrix.mulVec, dotProduct, ei] using ((hpres ei hei).1 k).1 0
    · rintro ⟨hnn, _⟩ v hv
      refine ⟨fun k => ⟨nonneg_sum Finset.univ (fun i => C (A k i) * v i) fun i _ => nonneg_mul (nonneg_C (hnn k i)) (hv.1 i).1, ?_⟩,
        fun k l hkl => absurd (show k.1 < l.1 from hkl) (by omega)⟩
      -- ∑_i C(A k i) * v i is real-rooted via cs_nonneg_sum_realRooted!
      let filt := (List.finRange n).filter fun i => decide (C (A k i) * v i ≠ 0)
      have hsum : ((A.map C).mulVec v) k = (filt.map fun i => C (A k i) * v i).sum := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        rw [fin_sum_eq_list_sum]; exact finset_filter_list_sum (List.finRange n) (fun i => C (A k i) * v i)
      rw [hsum]
      have hscale_both : ∀ (c : ℝ) (hc : 0 < c) {p q : ℝ[X]}, Interleaves p q → Interleaves p (C c * q) := by
        intro c hc p q ⟨hrp, hrq, hcase⟩
        refine ⟨hrp, realRooted_mul (realRooted_C c) hrq, ?_⟩
        rcases hcase with rfl | rfl | ⟨hlp, hlq, hl⟩
        · left; rfl
        · right; left; simp
        right; right; refine ⟨hlp, by rw [leadingCoeff_C_mul' c _]; positivity, ?_⟩
        have : sortedRoots (C c * q) = sortedRoots q := by unfold sortedRoots; rw [roots_C_mul _ hc.ne']
        rwa [this]
      apply cs_nonneg_sum_realRooted
      · intro p hp; rw [List.mem_map] at hp; obtain ⟨i, hi, rfl⟩ := hp; simpa [filt] using (List.mem_filter.mp hi).2
      · intro p hp; rw [List.mem_map] at hp; obtain ⟨i, _, rfl⟩ := hp; exact realRooted_mul (realRooted_C _) (hv.1 i).2
      · intro p hp; rw [List.mem_map] at hp; obtain ⟨i, hi, rfl⟩ := hp
        have hne : C (A k i) * v i ≠ 0 := by simpa [filt] using (List.mem_filter.mp hi).2
        exact nonneg_lc_pos (nonneg_mul (nonneg_C (hnn k i)) (hv.1 i).1) hne
      · intro p hp q hq; rw [List.mem_map] at hp hq
        obtain ⟨i, hi, rfl⟩ := hp; obtain ⟨j, hj, rfl⟩ := hq
        have hni : C (A k i) * v i ≠ 0 := by simpa [filt] using (List.mem_filter.mp hi).2
        have hnj : C (A k j) * v j ≠ 0 := by simpa [filt] using (List.mem_filter.mp hj).2
        have hvi0 := right_ne_zero_of_mul hni; have hvj0 := right_ne_zero_of_mul hnj
        have hai : 0 < A k i := lt_of_le_of_ne (hnn k i) fun h0 => hni (by simp [← h0])
        have haj : 0 < A k j := lt_of_le_of_ne (hnn k j) fun h0 => hnj (by simp [← h0])
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact ⟨v i, hvi0, hscale_both _ hai (interleaves_refl_of_nonneg (hv.1 i).1 (hv.1 i).2),
            hscale_both _ haj (hv.2 i j hij)⟩
        · exact ⟨C (A k i) * v i, hni,
            interleaves_refl_of_nonneg (nonneg_mul (nonneg_C hai.le) (hv.1 i).1) (realRooted_mul (realRooted_C _) (hv.1 i).2),
            interleaves_refl_of_nonneg (nonneg_mul (nonneg_C hai.le) (hv.1 i).1) (realRooted_mul (realRooted_C _) (hv.1 i).2)⟩
        · exact ⟨v j, hvj0, hscale_both _ hai (hv.2 j i hji),
            hscale_both _ haj (interleaves_refl_of_nonneg (hv.1 j).1 (hv.1 j).2)⟩

private lemma gLam_interleaves_entry {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p1 p2 q1 q2 : Bool)
    (h1 : p1 = true → q1 = true) (h2 : p2 = true → q2 = true)
    (h3 : p2 = true → p1 = true) (h4 : q2 = true → q1 = true) :
    Interleaves ((C a * X + C b) * (if p2 then X else 1) + (if q2 then X else 1))
      ((C a * X + C b) * (if p1 then X else 1) + (if q1 then X else 1)) := by
  have hlin_sr : ∀ c d : ℝ, 0 < c → sortedRoots (C c * X + C d) = [-d / c] := fun c d hc => by
    apply sortedRoots_eq_of_eq_prod hc.ne' (by simp)
    simp only [List.map_singleton, List.prod_singleton, mul_sub, ← C_mul]
    rw [show c * (-d / c) = -d by field_simp [hc.ne'], map_neg, sub_neg_eq_add]
  have hlin_lc : ∀ c d : ℝ, 0 < c → (C c * X + C d).leadingCoeff = c := fun c d hc => by
    exact linear_leadingCoeff hc.ne'
  have hquad_sr : ∀ c d : ℝ, 0 < c → 0 < d →
      sortedRoots (X * (C c * X + C d)) = [0, -d / c] := fun c d hc hd => by
    apply sortedRoots_eq_of_eq_prod hc.ne' (by simp; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_zero, sub_zero]
    have h1 : c * (-d / c) = -d := by field_simp [hc.ne']
    rw [show C c * (X * (X - C (-d / c))) = X * (C c * X - C c * C (-d / c)) by ring,
        ← map_mul, h1, map_neg, sub_neg_eq_add]
  have hquad_lc : ∀ c d : ℝ, 0 < c → (X * (C c * X + C d)).leadingCoeff = c := fun c d hc => by
    rw [leadingCoeff_mul, leadingCoeff_X, one_mul, hlin_lc c d hc]
  have hlin_lin : ∀ c1 d1 c2 d2 : ℝ, 0 < c1 → 0 < c2 → -d1 / c1 ≤ -d2 / c2 →
      Interleaves (C c1 * X + C d1) (C c2 * X + C d2) := fun c1 d1 c2 d2 hc1 hc2 hle =>
    ⟨realRooted_linear c1 d1, realRooted_linear c2 d2, Or.inr (Or.inr
      ⟨by rw [hlin_lc c1 d1 hc1]; exact hc1, by rw [hlin_lc c2 d2 hc2]; exact hc2, by
        rw [hlin_sr c1 d1 hc1, hlin_sr c2 d2 hc2]
        refine ⟨by simp, by simp, fun k hk _ => ?_, fun _ _ hk => by simp at hk⟩
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; simpa using hle⟩)⟩
  have hlin_quad : ∀ c1 d1 c2 d2 : ℝ, 0 < c1 → 0 < c2 → 0 < d2 →
      -d2 / c2 ≤ -d1 / c1 → -d1 / c1 ≤ 0 →
      Interleaves (C c1 * X + C d1) (X * (C c2 * X + C d2)) := fun c1 d1 c2 d2 hc1 hc2 hd2 hlo hhi =>
    ⟨realRooted_linear c1 d1, realRooted_mul realRooted_X (realRooted_linear c2 d2), Or.inr (Or.inr
      ⟨by rw [hlin_lc c1 d1 hc1]; exact hc1, by rw [hquad_lc c2 d2 hc2]; exact hc2, by
        rw [hlin_sr c1 d1 hc1, hquad_sr c2 d2 hc2 hd2]
        refine ⟨by simp, by simp, fun k hk _ => ?_, fun k hk _ => ?_⟩
        · have hk0 : k = 0 := by simp at hk; omega
          subst hk0; simpa using hhi
        · have hk0 : k = 0 := by simp at hk; omega
          subst hk0; simpa using hlo⟩)⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
    simp_all only [Bool.false_eq_true, imp_self, forall_const, Bool.true_eq_false, IsEmpty.forall_iff,
      ↓reduceIte]
  · -- [[1, 1], [1, 1]]: (aX + b+1) << (aX + b+1)
    rw [show (C a * X + C b) * 1 + 1 = C a * X + C (b + 1) by simp [map_add]; ring]
    exact hlin_lin a (b + 1) a (b + 1) ha ha le_rfl
  · -- [[1, 1], [X, 1]]: (aX + b+1) << ((a+1)X + b)
    rw [show (C a * X + C b) * 1 + 1 = C a * X + C (b + 1) by simp [map_add]; ring,
        show (C a * X + C b) * 1 + X = C (a + 1) * X + C b by simp [map_add]; ring]
    exact hlin_lin a (b + 1) (a + 1) b ha (by linarith)
      ((div_le_div_iff₀ ha (by linarith)).mpr (by nlinarith))
  · -- [[1, 1], [X, X]]: ((a+1)X + b) << ((a+1)X + b)
    rw [show (C a * X + C b) * 1 + X = C (a + 1) * X + C b by simp [map_add]; ring]
    exact hlin_lin (a + 1) b (a + 1) b (by linarith) (by linarith) le_rfl
  · -- [[X, 1], [X, 1]]: (aX + b+1) << X(aX + b+1)
    rw [show (C a * X + C b) * 1 + 1 = C a * X + C (b + 1) by simp [map_add]; ring,
        show (C a * X + C b) * X + X = X * (C a * X + C (b + 1)) by simp [map_add]; ring]
    exact hlin_quad a (b + 1) a (b + 1) ha ha (by linarith) le_rfl
      (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)
  · -- [[X, 1], [X, X]]: ((a+1)X + b) << X(aX + b+1)
    rw [show (C a * X + C b) * 1 + X = C (a + 1) * X + C b by simp [map_add]; ring,
        show (C a * X + C b) * X + X = X * (C a * X + C (b + 1)) by simp [map_add]; ring]
    exact hlin_quad (a + 1) b a (b + 1) (by linarith) ha (by linarith)
      ((div_le_div_iff₀ ha (by linarith)).mpr (by nlinarith))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  · -- [[X, X], [X, X]]: X(aX + b+1) << X(aX + b+1)
    rw [show (C a * X + C b) * X + X = X * (C a * X + C (b + 1)) by simp [map_add]; ring]
    have hnn := nonneg_mul nonneg_X (nonneg_add (nonneg_mul (nonneg_C ha.le) nonneg_X) (nonneg_C (by linarith : 0 ≤ b + 1)))
    exact interleaves_refl_of_nonneg hnn (realRooted_mul realRooted_X (realRooted_linear a (b + 1)))

end OMA.P_mo_68365_c2

theorem OMA.solution : type_of% @OMA.S_mo_68365_c2.main := by
  refine ⟨OMA.P_mo_68365_c2.lemma84, fun _ _ G hm hn => OMA.P_mo_68365_c2.branden_iff_of_two_le G hm hn, ?_, ?_,
    fun _ _ A => OMA.P_mo_68365_c2.tp2_iff A, ?_⟩
  · -- Conjunct 3: all-iterate characterization for n ≥ 2
    intro n G hn
    constructor
    · intro h
      exact (OMA.P_mo_68365_c2.branden_iff_of_two_le G hn hn).mp (by simpa using h 1)
    · intro hc j
      have h1 := (OMA.P_mo_68365_c2.branden_iff_of_two_le G hn hn).mpr hc
      induction j with
      | zero => intro v hv; simpa using hv
      | succ j ih =>
        intro v hv
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        exact h1 _ (ih v hv)
  · -- Conjunct 4: 1 × 1 case
    intro G
    constructor
    · intro h
      let v : Fin 1 → ℝ[X] := fun _ => 1
      have hv : OMA.S_mo_68365_c2.Interlacing v :=
        ⟨fun _ => ⟨OMA.P_mo_68365_c2.nonneg_C zero_le_one, OMA.P_mo_68365_c2.realRooted_C 1⟩,
         fun i j hij => absurd (show i.1 < j.1 from hij) (by omega)⟩
      have h1 := (h 1 v hv).1 0
      simpa [Matrix.mulVec, dotProduct, v] using h1
    · rintro ⟨hnn, hrr⟩ j v hv
      have hpow : ∀ k : ℕ, (G ^ k) 0 0 = (G 0 0) ^ k := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]
      refine ⟨fun i => ?_, fun i j hij => absurd (show i.1 < j.1 from hij) (by omega)⟩
      have hi0 : i = 0 := Fin.ext (by omega); subst hi0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hpow]
      exact ⟨OMA.P_mo_68365_c2.nonneg_mul (OMA.P_mo_68365_c2.nonneg_pow hnn j) (hv.1 0).1,
             OMA.P_mo_68365_c2.realRooted_mul (OMA.P_mo_68365_c2.realRooted_pow hrr j) (hv.1 0).2⟩
  · -- Conjunct 6: Branden Corollary 8.7 (G_λ family)
    intro m n lam hmono _ v hv
    by_cases hm : 2 ≤ m
    · by_cases hn : 2 ≤ n
      · refine (OMA.P_mo_68365_c2.branden_iff_of_two_le (OMA.S_mo_68365_c2.gLamMatrix lam) hm hn).mpr
          ⟨fun k i => by dsimp only [OMA.S_mo_68365_c2.gLamMatrix, Matrix.of_apply]; split_ifs; exact OMA.P_mo_68365_c2.nonneg_X; exact OMA.P_mo_68365_c2.nonneg_C zero_le_one,
           fun k l i j hkl hij a b ha hb => by
             simp only [OMA.S_mo_68365_c2.gLamMatrix, Matrix.of_apply]
             have heq : ∀ x : Prop, [Decidable x] → (if x then (X : ℝ[X]) else 1) = (if decide x then X else 1) := by
               intro x _; by_cases h : x <;> simp [h]
             rw [heq (i.1 < lam k), heq (j.1 < lam k), heq (i.1 < lam l), heq (j.1 < lam l)]
             exact OMA.P_mo_68365_c2.gLam_interleaves_entry ha hb _ _ _ _
               (fun h => decide_eq_true (lt_of_lt_of_le (of_decide_eq_true h) (hmono hkl.le)))
               (fun h => decide_eq_true (lt_of_lt_of_le (of_decide_eq_true h) (hmono hkl.le)))
               (fun h => decide_eq_true (lt_trans hij (of_decide_eq_true h)))
               (fun h => decide_eq_true (lt_trans hij (of_decide_eq_true h)))⟩ v hv
      · rcases Nat.eq_zero_or_pos n with rfl | _
        · exact ⟨fun _ => by simp [Matrix.mulVec, dotProduct, OMA.P_mo_68365_c2.nonneg_zero, OMA.P_mo_68365_c2.realRooted_zero],
            fun _ _ _ => by simp [Matrix.mulVec, dotProduct, OMA.S_mo_68365_c2.Interleaves, OMA.P_mo_68365_c2.realRooted_zero]⟩
        · have hn1 : n = 1 := by omega
          subst hn1
          refine ⟨fun k => ?_, fun k l hkl => ?_⟩
          · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, OMA.S_mo_68365_c2.gLamMatrix, Matrix.of_apply, Fin.val_zero]
            split_ifs
            · exact ⟨OMA.P_mo_68365_c2.nonneg_mul OMA.P_mo_68365_c2.nonneg_X (hv.1 0).1,
                     OMA.P_mo_68365_c2.realRooted_mul OMA.P_mo_68365_c2.realRooted_X (hv.1 0).2⟩
            · exact ⟨by simpa using (hv.1 0).1, by simpa using (hv.1 0).2⟩
          · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, OMA.S_mo_68365_c2.gLamMatrix, Matrix.of_apply, Fin.val_zero]
            have hle := hmono hkl.le
            by_cases hk0 : 0 < lam k
            · rw [if_pos hk0, if_pos (lt_of_lt_of_le hk0 hle)]
              exact OMA.P_mo_68365_c2.interleaves_refl_of_nonneg
                (OMA.P_mo_68365_c2.nonneg_mul OMA.P_mo_68365_c2.nonneg_X (hv.1 0).1)
                (OMA.P_mo_68365_c2.realRooted_mul OMA.P_mo_68365_c2.realRooted_X (hv.1 0).2)
            · rw [if_neg hk0, one_mul]
              by_cases hl0 : 0 < lam l
              · rw [if_pos hl0]
                have h1X : OMA.S_mo_68365_c2.Interleaves 1 X :=
                  ⟨OMA.P_mo_68365_c2.realRooted_C 1, OMA.P_mo_68365_c2.realRooted_X, Or.inr (Or.inr
                    ⟨by simp, by simp, by simp [OMA.P_mo_68365_c2.sortedRoots_eq_nil_of_natDegree_zero (natDegree_one (R := ℝ)),
                      OMA.P_mo_68365_c2.sortedRoots_length OMA.P_mo_68365_c2.realRooted_X X_ne_zero]⟩)⟩
                simpa [mul_comm] using OMA.P_mo_68365_c2.interleaves_mul_left (hv.1 0).2
                  (if h : v 0 = 0 then Or.inl h else Or.inr (OMA.P_mo_68365_c2.nonneg_lc_pos (hv.1 0).1 h)) h1X
              · rw [if_neg hl0, one_mul]
                exact OMA.P_mo_68365_c2.interleaves_refl_of_nonneg (hv.1 0).1 (hv.1 0).2
    · refine ⟨fun k => ⟨by
        simp only [Matrix.mulVec, dotProduct]
        exact OMA.P_mo_68365_c2.nonneg_sum Finset.univ (fun i => OMA.S_mo_68365_c2.gLamMatrix lam k i * v i) fun i _ => by
          dsimp only [OMA.S_mo_68365_c2.gLamMatrix, Matrix.of_apply]; split_ifs
          · exact OMA.P_mo_68365_c2.nonneg_mul OMA.P_mo_68365_c2.nonneg_X (hv.1 i).1
          · simpa using (hv.1 i).1, ?_⟩, fun k l hkl => absurd (show k.1 < l.1 from hkl) (by omega)⟩
      -- ∑_i gLam k i * v i: terms are X * v_i (for i < lam k) and v_i (for i ≥ lam k)
      let filt := (List.finRange n).filter fun i => decide (OMA.S_mo_68365_c2.gLamMatrix lam k i * v i ≠ 0)
      have hsum : ((OMA.S_mo_68365_c2.gLamMatrix lam).mulVec v) k =
          (filt.map fun i => OMA.S_mo_68365_c2.gLamMatrix lam k i * v i).sum := by
        simp only [Matrix.mulVec, dotProduct]
        rw [OMA.P_mo_68365_c2.fin_sum_eq_list_sum]
        exact OMA.P_mo_68365_c2.finset_filter_list_sum (List.finRange n) (fun i => OMA.S_mo_68365_c2.gLamMatrix lam k i * v i)
      rw [hsum]
      apply OMA.P_mo_68365_c2.cs_nonneg_sum_realRooted
      · intro p hp; rw [List.mem_map] at hp; obtain ⟨i, hi, rfl⟩ := hp; simpa [filt] using (List.mem_filter.mp hi).2
      · intro p hp; rw [List.mem_map] at hp; obtain ⟨i, _, rfl⟩ := hp
        dsimp only [OMA.S_mo_68365_c2.gLamMatrix, Matrix.of_apply]; split_ifs
        · exact OMA.P_mo_68365_c2.realRooted_mul OMA.P_mo_68365_c2.realRooted_X (hv.1 i).2
        · simpa using (hv.1 i).2
      · intro p hp; rw [List.mem_map] at hp; obtain ⟨i, hi, rfl⟩ := hp
        have hne : OMA.S_mo_68365_c2.gLamMatrix lam k i * v i ≠ 0 := by simpa [filt] using (List.mem_filter.mp hi).2
        exact OMA.P_mo_68365_c2.nonneg_lc_pos (by
          dsimp only [OMA.S_mo_68365_c2.gLamMatrix, Matrix.of_apply]; split_ifs
          · exact OMA.P_mo_68365_c2.nonneg_mul OMA.P_mo_68365_c2.nonneg_X (hv.1 i).1
          · simpa using (hv.1 i).1) hne
      · intro p hp q hq; rw [List.mem_map] at hp hq
        obtain ⟨i, hi, rfl⟩ := hp; obtain ⟨j, hj, rfl⟩ := hq
        have hni : OMA.S_mo_68365_c2.gLamMatrix lam k i * v i ≠ 0 := by simpa [filt] using (List.mem_filter.mp hi).2
        have hnj : OMA.S_mo_68365_c2.gLamMatrix lam k j * v j ≠ 0 := by simpa [filt] using (List.mem_filter.mp hj).2
        have hvi0 := right_ne_zero_of_mul hni; have hvj0 := right_ne_zero_of_mul hnj
        have hpair : ∀ (a b : Fin n), a < b → OMA.S_mo_68365_c2.gLamMatrix lam k a * v a ≠ 0 →
            OMA.S_mo_68365_c2.gLamMatrix lam k b * v b ≠ 0 →
            ∃ h : ℝ[X], h ≠ 0 ∧ OMA.S_mo_68365_c2.Interleaves h (OMA.S_mo_68365_c2.gLamMatrix lam k a * v a) ∧
              OMA.S_mo_68365_c2.Interleaves h (OMA.S_mo_68365_c2.gLamMatrix lam k b * v b) := by
          intro a b hab hna hnb
          have hva0 := right_ne_zero_of_mul hna; have hvb0 := right_ne_zero_of_mul hnb
          dsimp only [OMA.S_mo_68365_c2.gLamMatrix, Matrix.of_apply]
          by_cases hbl : b.1 < lam k
          · rw [if_pos (lt_trans (show a.1 < b.1 from hab) hbl), if_pos hbl]
            exact ⟨X * v a, mul_ne_zero X_ne_zero hva0,
              OMA.P_mo_68365_c2.interleaves_refl_of_nonneg (OMA.P_mo_68365_c2.nonneg_mul OMA.P_mo_68365_c2.nonneg_X (hv.1 a).1)
                (OMA.P_mo_68365_c2.realRooted_mul OMA.P_mo_68365_c2.realRooted_X (hv.1 a).2),
              OMA.P_mo_68365_c2.interleaves_mul_left OMA.P_mo_68365_c2.realRooted_X
                (Or.inr (by rw [leadingCoeff_X]; exact zero_lt_one)) (hv.2 a b hab)⟩
          · rw [if_neg hbl, one_mul]
            by_cases hal : a.1 < lam k
            · rw [if_pos hal]
              -- common interleaver of (X * v a) and (v b) is (v b) since v a << v b => v b << X * v a!
              exact ⟨v b, hvb0,
                OMA.P_mo_68365_c2.interleaves_X_swap (hv.1 a).1 (hv.1 b).1 (hv.2 a b hab),
                OMA.P_mo_68365_c2.interleaves_refl_of_nonneg (hv.1 b).1 (hv.1 b).2⟩
            · rw [if_neg hal, one_mul]
              exact ⟨v a, hva0, OMA.P_mo_68365_c2.interleaves_refl_of_nonneg (hv.1 a).1 (hv.1 a).2, hv.2 a b hab⟩
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact hpair i j hij hni hnj
        · exact ⟨_, hni,
            OMA.P_mo_68365_c2.interleaves_refl_of_nonneg
              (by dsimp only [OMA.S_mo_68365_c2.gLamMatrix, Matrix.of_apply]; split_ifs
                  · exact OMA.P_mo_68365_c2.nonneg_mul OMA.P_mo_68365_c2.nonneg_X (hv.1 i).1
                  · simpa using (hv.1 i).1)
              (by dsimp only [OMA.S_mo_68365_c2.gLamMatrix, Matrix.of_apply]; split_ifs
                  · exact OMA.P_mo_68365_c2.realRooted_mul OMA.P_mo_68365_c2.realRooted_X (hv.1 i).2
                  · simpa using (hv.1 i).2),
            OMA.P_mo_68365_c2.interleaves_refl_of_nonneg
              (by dsimp only [OMA.S_mo_68365_c2.gLamMatrix, Matrix.of_apply]; split_ifs
                  · exact OMA.P_mo_68365_c2.nonneg_mul OMA.P_mo_68365_c2.nonneg_X (hv.1 i).1
                  · simpa using (hv.1 i).1)
              (by dsimp only [OMA.S_mo_68365_c2.gLamMatrix, Matrix.of_apply]; split_ifs
                  · exact OMA.P_mo_68365_c2.realRooted_mul OMA.P_mo_68365_c2.realRooted_X (hv.1 i).2
                  · simpa using (hv.1 i).2)⟩
        · obtain ⟨h, hh0, hh1, hh2⟩ := hpair j i hji hnj hni
          exact ⟨h, hh0, hh2, hh1⟩
