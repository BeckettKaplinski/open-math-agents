import OMAReductions.R_binary_composition_function_2_adic_limit_algebraicity_R1
import Mathlib

-- Credit: @Qwert-ly
-- Preserves upstream credits: @cenyejinxi (statement), @para1lel (reduction R1)
-- Credit: @cenyejinxi
-- Credit: @para1lel
-- Exact-equivalence reduction of Alkauskas's 2-adic algebraicity problem for the binary composition
-- function theta(n) (OEIS A023359, arXiv:1003.1064 & arXiv:1609.09842 Problem 13).
-- Source: https://arxiv.org/abs/1609.09842 (Problem 13, Section 10: Binary composition function),
-- on the limits shown to exist in https://arxiv.org/abs/1003.1064 (Section 2, after Theorem 2)
-- G. Alkauskas, 2010

namespace AlkauskasH1
open Finset OMA.S_binary_composition_function_2_adic_limit_algebraicity
open OMA.R_binary_composition_function_2_adic_limit_algebraicity_R1

-- F n s is the coefficient at n after translating by s, extended by zero.
private noncomputable def F (n s : ℕ) : ℤ := if s ≤ n then (ϑ (n - s) : ℤ) else 0

private lemma expandF (N n s : ℕ) (hn : n < N) :
    F n s = (if s = n then 1 else 0) + ∑ r ∈ range N, F n (s + 2 ^ r) := by
  rcases lt_trichotomy s n with h | heq | h
  · rw [F, if_pos h.le, if_neg h.ne, zero_add, ϑ_recurrence (n - s) (by omega), Nat.cast_sum]
    have hp : n - s < 2 ^ N := lt_trans (by omega) (Nat.lt_two_pow_self (n := N))
    have hl := Nat.log_lt_of_lt_pow (by omega : n - s ≠ 0) hp
    rw [← sum_subset (f := fun r => F n (s + 2 ^ r))
      (range_mono (show Nat.log 2 (n - s) + 1 ≤ N from hl)) ?_]
    · apply sum_congr rfl
      intro r hr
      have := Nat.pow_le_of_le_log (by omega : n - s ≠ 0)
        (Nat.le_of_lt_succ (mem_range.mp hr) : r ≤ Nat.log 2 (n - s))
      rw [F, if_pos (by omega : s + 2 ^ r ≤ n), Nat.sub_sub]
    · intro r _ hr
      rw [F, if_neg]
      intro he
      exact hr (mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ r ≤ n - s))))
  · subst n
    have hz (r : ℕ) : F s (s + 2 ^ r) = 0 := by
      have := Nat.two_pow_pos r
      exact if_neg (by omega : ¬ s + 2 ^ r ≤ s)
    simp only [hz, sum_const_zero, add_zero]
    simp [F, ϑ_zero]
  · have hz (r : ℕ) : F n (s + 2 ^ r) = 0 := by
      have := Nat.two_pow_pos r
      exact if_neg (by omega : ¬ s + 2 ^ r ≤ n)
    simp only [hz, sum_const_zero, add_zero]
    rw [F, if_neg h.not_ge, if_neg h.ne']

-- A pair stores the larger exponent first.
private def pairs (N : ℕ) : Finset (Σ _ : ℕ, ℕ) := (range N).sigma fun r => range r

private lemma squareSum (f : ℕ → ℕ → ℤ) (hs : ∀ i j, f i j = f j i) (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N, f i j) =
      (∑ i ∈ range N, f i i) + 2 * ∑ p ∈ pairs N, f p.1 p.2 := by
  rw [pairs, sum_sigma]
  induction N with
  | zero => simp
  | succ N ih =>
    have col : (∑ i ∈ range N, f i N) = ∑ i ∈ range N, f N i :=
      sum_congr rfl fun i _ => hs i N
    simp only [sum_range_succ, sum_add_distrib, ih, col]
    ring

private def weight : List ℕ → ℕ
  | [] => 0
  | e :: l => 2 ^ e + weight l

private def pack (x : (Σ _ : ℕ, ℕ) × List ℕ) := x.1.1 :: x.1.2 :: x.2

-- One free exponent and t ordered pairs encode the coefficient of A times B^t.
private def codes (N : ℕ) : ℕ → Finset (List ℕ)
  | 0 => (range N).image fun r => [r]
  | t + 1 => (pairs N ×ˢ codes N t).image pack

private def coeff (N t n s : ℕ) : ℤ :=
  ∑ l ∈ codes N t, if s + weight l = n + t + 1 then (1 : ℤ) else 0

private lemma coeff_succ (N t n s : ℕ) :
    coeff N (t + 1) n s =
      ∑ p ∈ pairs N, coeff N t (n + 1) (s + 2 ^ p.1 + 2 ^ p.2) := by
  have hinj : Function.Injective pack := by
    rintro ⟨⟨i,j⟩,l⟩ ⟨⟨a,b⟩,u⟩ he
    simp only [pack, List.cons.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    rfl
  unfold coeff
  rw [codes, sum_image hinj.injOn, sum_product]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro l _
  simp only [pack, weight, add_assoc, add_left_comm, add_comm]

-- Expand twice at n+1. The diagonal is the original sum shifted one place.
private lemma step (N n s : ℕ) (hn : n + 1 < N) :
    F n s = coeff N 0 n s +
      2 * ∑ p ∈ pairs N, F (n + 1) (s + 2 ^ p.1 + 2 ^ p.2) := by
  let g (r : ℕ) := F (n + 1) (s + 2 ^ r)
  have diag : (∑ i ∈ range N, g (i + 1)) + F n s = ∑ i ∈ range N, g i := by
    have h0 : g 0 = F n s := by simp [g, F]
    have hN : g N = 0 := by
      have := Nat.lt_two_pow_self (n := N)
      exact if_neg (by omega : ¬ s + 2 ^ N ≤ n + 1)
    rw [← h0, ← sum_range_succ' g, sum_range_succ, hN, add_zero]
  let f (i j : ℕ) := F (n + 1) (s + 2 ^ i + 2 ^ j)
  have hf (i j : ℕ) : f i j = f j i :=
    congrArg (F (n + 1)) (add_right_comm s (2 ^ i) (2 ^ j))
  have hd (i : ℕ) : f i i = g (i + 1) := by
    simp only [f, g, pow_succ, mul_two, add_assoc]
  have ha : coeff N 0 n s =
      ∑ i ∈ range N, if s + 2 ^ i = n + 1 then (1 : ℤ) else 0 := by
    have hi : Function.Injective (fun i : ℕ => [i]) := by intro i j; simp
    simp only [coeff, codes, sum_image hi.injOn, weight, add_zero]
  have hsum : (∑ i ∈ range N, g i) = ∑ i ∈ range N,
      ((if s + 2 ^ i = n + 1 then 1 else 0) + ∑ j ∈ range N, f i j) :=
    sum_congr rfl fun i _ => expandF N (n + 1) (s + 2 ^ i) hn
  rw [sum_add_distrib, ← ha, squareSum f hf] at hsum
  simp only [hd] at hsum
  change F n s = coeff N 0 n s + 2 * ∑ p ∈ pairs N, f p.1 p.2
  linarith only [diag, hsum]

private lemma truncateF (N m n s : ℕ) (hn : n + m < N) :
    (2 : ℤ) ^ m ∣ F n s - ∑ t ∈ range m, 2 ^ t * coeff N t n s := by
  induction m generalizing n s with
  | zero => simp
  | succ m ih =>
    rw [step N n s (by omega), sum_range_succ' (fun t => (2 : ℤ) ^ t * coeff N t n s)]
    simp only [pow_succ', coeff_succ, pow_zero, one_mul, mul_assoc, ← mul_sum]
    rw [show ∀ a b c : ℤ, a + 2 * b - (2 * c + a) = 2 * (b - c) by intros; ring]
    apply mul_dvd_mul_left
    simp_rw [mul_sum]
    rw [sum_comm, ← sum_sub_distrib]
    exact dvd_sum fun p _ => ih _ _ (by omega)

-- Below level h keep only the small terms. For cap, replace each large term by 2^h.
private def low (h : ℕ) : List ℕ → ℕ
  | [] => 0
  | e :: l => (if e < h then 2 ^ e else 0) + low h l

private def cap (h : ℕ) : List ℕ → ℕ
  | [] => 0
  | e :: l => (if e < h then 2 ^ e else 2 ^ h) + cap h l

private lemma low_mod (h : ℕ) (l : List ℕ) : low h l ≡ weight l [MOD 2 ^ h] := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [low, weight]
    apply Nat.ModEq.add _ ih
    split
    · rfl
    · exact (pow_dvd_pow (2 : ℕ) (by omega : h ≤ e)).modEq_zero_nat.symm

private lemma bounds (h : ℕ) (l : List ℕ) :
    low h l ≤ low (h + 1) l ∧ low h l ≤ cap h l ∧ cap h l ≤ l.length * 2 ^ h ∧
    cap (h + 1) l + low (h + 1) l ≤ 2 * cap h l := by
  induction l with
  | nil => simp [low, cap]
  | cons e l ih =>
    simp only [low, cap, List.length_cons, Nat.add_mul, one_mul, pow_succ]
    have hpow : 0 < 2 ^ h := Nat.two_pow_pos h
    by_cases he : e < h
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) he.le
      simp only [if_pos he, if_pos (show e < h + 1 by omega)]
      omega
    · by_cases he' : e < h + 1
      · have eq : e = h := by omega
        subst e
        simp only [if_neg (lt_irrefl h), if_pos (show h < h + 1 by omega)]
        omega
      · simp only [if_neg he, if_neg he']
        omega

private lemma low_eq {l : List ℕ} {k R h : ℕ} (hw : weight l = 2 ^ k + R)
    (hk : h ≤ k) (hr : R < 2 ^ h) (hs : low h l < 2 ^ h) : low h l = R := by
  have hm := low_mod h l
  rw [hw] at hm
  have hz := (pow_dvd_pow (2 : ℕ) hk).modEq_zero_nat
  have he : low h l ≡ R [MOD 2 ^ h] := hm.trans (by simpa using hz.add (Nat.ModEq.refl R))
  exact he.eq_of_lt_of_lt hs hr

-- An excess at level h persists up to k and costs one more term per level.
private lemma carry (l : List ℕ) (k R : ℕ) (hw : weight l = 2 ^ k + R)
    (d h : ℕ) (hd : h + d = k) (hr : R < 2 ^ h) (hex : R < low h l) :
    (d + 1) * 2 ^ h ≤ cap h l := by
  have excess (a : ℕ) (ha : a ≤ k) (hs : R < 2 ^ a) (hx : R < low a l) :
      2 ^ a ≤ low a l := le_of_not_gt fun hlt => hx.ne' (low_eq hw ha hs hlt)
  induction d generalizing h with
  | zero =>
    simpa using (excess h (by omega) hr hex).trans (bounds h l).2.1
  | succ d ih =>
    have hr' : R < 2 ^ (h + 1) := by rw [pow_succ]; omega
    have hx := hex.trans_le (bounds h l).1
    have hnext := ih (h + 1) (by omega) hr' hx
    have hlow := excess (h + 1) (by omega) hr' hx
    have hc := (bounds h l).2.2.2
    rw [pow_succ, ← mul_assoc] at hnext
    rw [pow_succ] at hlow
    change (d + 1 + 1) * 2 ^ h ≤ cap h l
    rw [Nat.add_mul (d + 1), one_mul]
    omega

private lemma split_low (l : List ℕ) (k R h : ℕ) (hw : weight l = 2 ^ k + R)
    (hk : h + l.length ≤ k) (hr : R < 2 ^ h) : low h l = R := by
  by_cases hx : R < low h l
  · have hb := (carry l k R hw (k - h) h (by omega) hr hx).trans (bounds h l).2.2.1
    exact False.elim ((Nat.mul_lt_mul_of_pos_right (by omega : l.length < k - h + 1)
      (Nat.two_pow_pos h)).not_ge hb)
  · exact low_eq hw (by omega : h ≤ k) hr (by omega)

private lemma mem_next {l : List ℕ} {N t : ℕ} :
    l ∈ codes N (t + 1) ↔
      ∃ i j u, i < N ∧ j < i ∧ u ∈ codes N t ∧ i :: j :: u = l := by
  rw [codes, mem_image]
  constructor
  · rintro ⟨⟨⟨i,j⟩,u⟩,hx,rfl⟩
    simp only [mem_product, pairs, mem_sigma, mem_range] at hx
    exact ⟨i,j,u,hx.1.1,hx.1.2,hx.2,rfl⟩
  · rintro ⟨i,j,u,hi,hj,hu,rfl⟩
    exact ⟨(⟨i,j⟩,u), mem_product.mpr
      ⟨mem_sigma.mpr ⟨mem_range.mpr hi, mem_range.mpr hj⟩,hu⟩, rfl⟩

private lemma code_length {N t : ℕ} {l : List ℕ} (hl : l ∈ codes N t) :
    l.length = 2 * t + 1 := by
  induction t generalizing l with
  | zero =>
    rw [codes, mem_image] at hl
    obtain ⟨i,_,rfl⟩ := hl
    rfl
  | succ t ih =>
    obtain ⟨i,j,u,_,_,hu,rfl⟩ := mem_next.mp hl
    simp only [List.length_cons, ih hu]
    omega

private lemma map_code {N M t : ℕ} {l : List ℕ} (hl : l ∈ codes N t)
    (f : ℕ → ℕ) (P : ℕ → Prop) (hp : ∀ i ∈ l, P i)
    (hb : ∀ i, P i → i < N → f i < M)
    (hs : ∀ i j, P i → P j → j < i → f j < f i) : l.map f ∈ codes M t := by
  induction t generalizing l with
  | zero =>
    rw [codes, mem_image] at hl ⊢
    obtain ⟨i,hi,rfl⟩ := hl
    exact ⟨f i, mem_range.mpr (hb i (hp i (by simp)) (mem_range.mp hi)), rfl⟩
  | succ t ih =>
    obtain ⟨i,j,u,hi,hj,hu,rfl⟩ := mem_next.mp hl
    simp only [List.forall_mem_cons] at hp
    exact mem_next.mpr ⟨f i,f j,u.map f,hb i hp.1 hi,hs i j hp.1 hp.2.1 hj,
      ih hu hp.2.2,rfl⟩

private def up (h e : ℕ) := if e < h then e else e + 1
private def down (h e : ℕ) := if e < h then e else e - 1

private lemma up_weight (h : ℕ) (l : List ℕ) :
    weight (l.map (up h)) + low h l = 2 * weight l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons, weight, low]
    by_cases he : e < h
    · rw [show up h e = e from if_pos he, if_pos he]; omega
    · rw [show up h e = e + 1 from if_neg he, if_neg he, pow_succ]; omega

private lemma down_weight (h : ℕ) (l : List ℕ) (hs : low (h + 1) l < 2 ^ h) :
    h ∉ l ∧ (l.map (down h)).map (up h) = l ∧
      2 * weight (l.map (down h)) = weight l + low (h + 1) l := by
  induction l with
  | nil => exact ⟨by simp, rfl, rfl⟩
  | cons e l ih =>
    rw [low] at hs
    obtain ⟨hn,hi,hw⟩ := ih (by omega)
    have he : e ≠ h := by
      rintro rfl
      rw [if_pos (Nat.lt_succ_self _)] at hs
      omega
    refine ⟨by simp [he.symm, hn], ?_, ?_⟩
    · have inv : up h (down h e) = e := by unfold up down; split_ifs <;> omega
      simp only [List.map_cons, inv, hi]
    · simp only [List.map_cons, weight, low]
      rcases lt_or_gt_of_ne he with he' | he'
      · rw [down, if_pos he', if_pos (show e < h + 1 by omega)]
        omega
      · have heq : 2 ^ (e - 1) * 2 = (2 : ℕ) ^ e := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [down, if_neg (by omega : ¬ e < h), if_neg (by omega : ¬ e < h + 1)]
        omega

private lemma stable (N t k : ℕ) (hk : 4 * t + 4 ≤ k) (hn : t + 1 < N) :
    coeff N t (2 ^ k) 0 = coeff (N + 1) t (2 ^ (k + 1)) 0 := by
  let h := t + 1
  have hh : h = t + 1 := rfl
  have hr : t + 1 < 2 ^ h := Nat.lt_two_pow_self (n := h)
  have small (l : List ℕ) (hl : l ∈ codes (N + 1) t)
      (hw : weight l = 2 ^ (k + 1) + (t + 1)) : low (h + 1) l = t + 1 := by
    apply split_low l (k + 1) (t + 1) _ hw
    · rw [code_length hl]; omega
    · rw [pow_succ]; omega
  simp only [coeff, zero_add, add_assoc, sum_boole]
  apply congrArg (Nat.cast : ℕ → ℤ)
  refine card_bij' (fun l _ => l.map (up h)) (fun l _ => l.map (down h)) ?_ ?_ ?_ ?_
  · intro l hl
    obtain ⟨hc,hw⟩ := mem_filter.mp hl
    refine mem_filter.mpr ⟨map_code hc (up h) (fun _ => True) (by simp) ?_ ?_, ?_⟩
    · intros; unfold up; split_ifs <;> omega
    · intros; unfold up; split_ifs <;> omega
    · have hs := split_low l k (t + 1) h hw (by rw [code_length hc]; omega) hr
      have := up_weight h l
      rw [pow_succ]
      omega
  · intro l hl
    obtain ⟨hc,hw⟩ := mem_filter.mp hl
    have hs := small l hc hw
    obtain ⟨hne,_,he⟩ := down_weight h l (hs.trans_lt hr)
    refine mem_filter.mpr ⟨map_code hc (down h) (fun i => i ≠ h) ?_ ?_ ?_, ?_⟩
    · intro i hi heq; exact hne (heq ▸ hi)
    · intros; unfold down; split_ifs <;> omega
    · intros; unfold down; split_ifs <;> omega
    · rw [pow_succ] at hw
      omega
  · intro l _
    have inv : down h ∘ up h = id := by
      funext e
      simp only [Function.comp_apply, id_eq, up, down]
      split_ifs <;> omega
    rw [List.map_map, inv, List.map_id]
  · intro l hl
    obtain ⟨hc,hw⟩ := mem_filter.mp hl
    exact (down_weight h l ((small l hc hw).trans_lt hr)).2.1

end AlkauskasH1

open Finset AlkauskasH1 in
theorem OMA.solution : OMA.R_binary_composition_function_2_adic_limit_algebraicity_R1.H1 := by
  intro m
  refine ⟨4 * m + 4, fun k hk => ?_⟩
  let N := 2 ^ (k + 1) + m + 2
  have hN : N = 2 ^ (k + 1) + m + 2 := rfl
  have hp : 2 ^ k ≤ (2 : ℕ) ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have a := truncateF N m (2 ^ k) 0 (by omega)
  have b := truncateF (N + 1) m (2 ^ (k + 1)) 0 (by omega)
  have eq : (∑ t ∈ range m, (2 : ℤ) ^ t * coeff N t (2 ^ k) 0) =
      ∑ t ∈ range m, (2 : ℤ) ^ t * coeff (N + 1) t (2 ^ (k + 1)) 0 := by
    apply sum_congr rfl
    intro t ht
    rw [mem_range] at ht
    rw [stable N t k (by omega) (by omega)]
  rw [eq] at a
  simpa only [sub_sub_sub_cancel_right, F, Nat.zero_le, if_true, Nat.sub_zero] using dvd_sub b a
