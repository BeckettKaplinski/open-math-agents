import OMAStatements.S_oeis_a287519
import Mathlib

/-!
Adapted from @alireza-karimi's proof of A287186 (PR #62374) and the companion
proof of A287519. Dekking's three tiles have at most one true bit apiece,
and every complete tile has at least as many false bits as true bits.
Consequently every prefix has at most one more true bit than false bits.
The block error estimate then gives the limit for zero positions.
-/

namespace Proof_S_oeis_a287519

open OMA.S_oeis_a287519

-- Dekking's three-letter substitution and its binary decoration (OEIS A287372).
inductive Tile
  | a | b | c

open Tile

def code : Tile → List Bool
  | a => [false, false]
  | b => [true, false, false, false]
  | c => [false, false, false, true, false, false, false]

def rule : Tile → List Tile
  | a => [b]
  | b => [c]
  | c => [b, a, a, b]

def block : ℕ → Tile → List Bool
  | 0, x => code x
  | n + 1, x => (rule x).flatMap (block n)

def letters : ℕ → Tile → List Tile
  | 0, x => [x]
  | n + 1, x => (rule x).flatMap (letters n)

def seed : Bool → Tile
  | true => b
  | false => c

lemma replace_block (n : ℕ) (x : Tile) (w : List Bool) :
    replace (block n x ++ w) = block (n + 1) x ++ replace w := by
  induction n generalizing x w with
  | zero => cases x <;> rfl
  | succ n ih =>
    cases x <;> simp [block, rule, List.append_assoc, ih]

lemma iterate_block (n : ℕ) : replace^[n] [false,false] = block n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simpa [replace] using replace_block n a []

lemma block_b (n : ℕ) : block n b = block (n + 1) a := by
  simp [block, rule]

lemma block_c (n : ℕ) : block n c = block (n + 2) a := by
  simp [block, rule]

lemma stage_block (odd : Bool) (k : ℕ) : stage odd k = block (2*k) (seed odd) := by
  cases odd <;> simp [stage, iterate_block, seed, block_b, block_c]

lemma decompose (k j : ℕ) (x : Tile) :
    block (k + j) x = (letters j x).flatMap (block k) := by
  induction j generalizing x with
  | zero => simp [letters]
  | succ j ih =>
    rw [Nat.add_succ, block, letters, List.flatMap_assoc]
    congr 1
    funext y
    exact ih y

lemma double_block (n : ℕ) (odd : Bool) :
    ∃ w, block (n + 2) (seed odd) = block n (seed odd) ++ w ++ block n (seed odd) := by
  cases odd
  · refine ⟨block n b ++ block n b, ?_⟩
    simp [seed, block, rule, List.append_assoc]
  · refine ⟨block n a ++ block n a, ?_⟩
    simp [seed, block, rule, List.append_assoc]

lemma stage_mono (odd : Bool) {k j : ℕ} (h : k ≤ j) : stage odd k <+: stage odd j := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ j _ ih =>
    apply ih.trans
    rw [stage_block, stage_block, show 2*(j+1) = 2*j+2 by omega]
    obtain ⟨w, hw⟩ := double_block (2*j) odd
    exact ⟨w ++ block (2*j) (seed odd), by rw [hw, List.append_assoc]⟩

lemma letters_begin (j : ℕ) (odd : Bool) :
    ∃ xs, letters (2*j) (seed odd) = seed odd :: xs := by
  induction j with
  | zero => exact ⟨[], rfl⟩
  | succ j ih =>
    obtain ⟨xs, hx⟩ := ih
    rw [show 2*(j+1) = 2*j+2 by omega]
    cases odd
    · simp only [seed] at hx ⊢
      simp [letters, rule, hx]
    · simp only [seed] at hx ⊢
      simp [letters, rule, hx]

lemma stage_decompose (odd : Bool) (k j : ℕ) :
    ∃ xs : List Tile, stage odd (k+j) =
      block (2*k) (seed odd) ++ xs.flatMap (block (2*k)) := by
  obtain ⟨xs, hx⟩ := letters_begin j odd
  refine ⟨xs, ?_⟩
  rw [stage_block, Nat.mul_add, decompose, hx, List.flatMap_cons]

lemma stage_count (odd bit : Bool) (k : ℕ) : k+1 ≤ (stage odd k).count bit := by
  induction k with
  | zero => cases odd <;> cases bit <;> decide
  | succ k ih =>
    rw [stage_block] at ih ⊢
    rw [show 2*(k+1) = 2*k+2 by omega]
    obtain ⟨w, hw⟩ := double_block (2*k) odd
    rw [hw]
    simp only [List.count_append]
    omega

lemma split_count (w : List Bool) (bit : Bool) (n : ℕ)
    (hn : 0 < n) (hc : n ≤ w.count bit) :
    ∃ u v, w = u ++ bit :: v ∧ n = u.count bit + 1 := by
  induction w generalizing n with
  | nil => simp at hc; omega
  | cons x xs ih =>
    by_cases hx : x = bit
    · subst x
      have hcount : (bit :: xs).count bit = xs.count bit + 1 := by simp
      by_cases h : n = 1
      · exact ⟨[], xs, rfl, by simpa using h⟩
      · obtain ⟨u,v, hu, hv⟩ := ih (n-1) (by omega) (by omega)
        exact ⟨bit::u, v, by simp [hu], by simp; omega⟩
    · have hcount : (x :: xs).count bit = xs.count bit := by simp [hx]
      obtain ⟨u,v, hu, hv⟩ := ih n hn (by omega)
      exact ⟨x::u, v, by simp [hu], by simpa [hx] using hv⟩




lemma occurs_exists (odd bit : Bool) {n : ℕ} (hn : 0 < n) :
    ∃ p, Occurs odd bit n p := by
  obtain ⟨u,v,he,hc⟩ := split_count (stage odd n) bit n hn
    (by have := stage_count odd bit n; omega)
  exact ⟨u.length + 1, n, u, v, he, hc, rfl⟩

lemma position_occurs (odd bit : Bool) {n : ℕ} (hn : 0 < n) :
    Occurs odd bit n (position odd bit n) :=
  Nat.sInf_mem (occurs_exists odd bit hn)


lemma tile_prefix (xs : List Tile) (u : List Bool) (h : u <+: xs.flatMap code) :
    u.count true ≤ u.count false+1 := by
  induction xs generalizing u with
  | nil => simp at h; simp [h]
  | cons x xs ih =>
    obtain ⟨v,hv⟩ := h
    rw [List.flatMap_cons] at hv
    rcases List.append_eq_append_iff.mp hv with ⟨t,he,_⟩ | ⟨t,rfl,ht⟩
    · have a : u <+: code x := ⟨t,he.symm⟩
      have := a.count_le true
      have : (code x).count true ≤ 1 := by cases x <;> decide
      omega
    · have := ih t ⟨v,ht.symm⟩
      have : (code x).count true ≤ (code x).count false := by cases x <;> decide
      simp only [List.count_append]
      omega

lemma bit_counts (w : List Bool) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simp <;> omega

lemma odd_zero_bounds (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ ratio true false n ∧ ratio true false n ≤ 2 := by
  obtain ⟨k,u,v,hk,hc,hp⟩ := position_occurs true false hn
  have h := tile_prefix (letters (2*k) (seed true)) u (by
    refine ⟨false :: v, ?_⟩
    simpa [stage_block,block] using (hk.symm.trans ((stage_block true k).trans
      (by simpa [block] using decompose 0 (2*k) (seed true)))))
  have := bit_counts u
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0<n from hn)
  rw [ratio,le_div_iff₀ hnR,div_le_iff₀ hnR,one_mul,hp,hc]
  norm_cast
  omega

lemma root_exists :
    ∃ l : ℝ, 176929/100000 ≤ l ∧ l ≤ 176930/100000 ∧ l^3 = 2*l+2 := by
  let f : ℝ → ℝ := fun x => x^3 - (2*x+2)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hz : (0 : ℝ) ∈ Set.Icc (f (176929/100000)) (f (176930/100000)) := by
    constructor <;> norm_num [f]
  obtain ⟨l, hl, he⟩ := intermediate_value_Icc
    (by norm_num : (176929/100000 : ℝ) ≤ 176930/100000) hf.continuousOn hz
  exact ⟨l, hl.1, hl.2, by dsimp [f] at he; linarith⟩

noncomputable def slope (l : ℝ) : ℝ := (3+4*l+2*l^2)/(1+l)


lemma slope_range {l : ℝ} (hlo : 176929/100000 ≤ l) (hhi : l ≤ 176930/100000) :
    5899/1000 < slope l ∧ slope l < 5900/1000 := by
  have he : 0 < 1+l := by linarith
  have hL := mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ l+176929/100000 by linarith)
  have hU := mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ 176930/100000+l by linarith)
  rw [slope, lt_div_iff₀ he, div_lt_iff₀ he]
  constructor <;> nlinarith only [hlo, hhi, hL, hU]

lemma block_recur (n : ℕ) :
    block (n+3) a = block (n+1) a ++ block n a ++ block n a ++ block (n+1) a := by
  simp [block, rule, List.append_assoc]

noncomputable def defect (m : ℝ) (w : List Bool) : ℝ :=
  (w.length : ℝ) - m * (w.count true : ℝ)

lemma defect_append (m : ℝ) (u v : List Bool) :
    defect m (u ++ v) = defect m u + defect m v := by
  simp only [defect, List.length_append, List.count_append, Nat.cast_add]
  ring

noncomputable def mass (n : ℕ) : ℝ := (block n a).length

noncomputable def err (l : ℝ) (n : ℕ) : ℝ := defect (slope l) (block n a)

lemma mass_recur (n : ℕ) : mass (n+3) = 2*mass (n+1) + 2*mass n := by
  simp only [mass, block_recur, List.length_append, Nat.cast_add]
  ring

lemma err_recur (l : ℝ) (n : ℕ) : err l (n+3) = 2*err l (n+1) + 2*err l n := by
  simp only [err, block_recur, defect_append]
  ring

lemma err_quad {l : ℝ} (hl : 1 < l) (he : l^3 = 2*l+2) (n : ℕ) :
    err l (n+2) + l*err l (n+1) + (l^2-2)*err l n = 0 := by
  induction n with
  | zero =>
    norm_num [err, defect, block, rule, code]
    have h : (1+l)*slope l = 3+4*l+2*l^2 := by
      rw [slope]
      field_simp
    linarith
  | succ n ih =>
    have hf : l*(l^2-2) = 2 := by linear_combination he
    change err l (n+3) + l*err l (n+2) + (l^2-2)*err l (n+1) = 0
    linear_combination err_recur l n + l*ih - err l n*hf

lemma err_four {l : ℝ} (hl : 1 < l) (he : l^3 = 2*l+2) (n : ℕ) :
    err l (n+4) = (2-2*l)*err l (n+1) - 2*(l^2-2)*err l n := by
  have hr := err_recur l (n+1)
  change err l (n+4) = 2*err l (n+2) + 2*err l (n+1) at hr
  linear_combination hr + 2*err_quad hl he n

lemma abs_defect (m : ℝ) (w : List Bool) :
    |defect m w| ≤ (1 + |m|) * (w.length : ℝ) := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ w.length by positivity),abs_of_nonneg (show (0:ℝ) ≤ w.count true by positivity),add_mul,one_mul]
  gcongr
  exact List.count_le_length

-- The error relative to block length contracts by 4/5 every four substitutions.
lemma small_blocks {l δ : ℝ} (hlo : 176929/100000 ≤ l) (hhi : l ≤ 176930/100000)
    (he : l^3 = 2*l+2) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ x, |defect (slope l) (block (2*K) x)| ≤ δ * (block (2*K) x).length := by
  let c := 1+|slope l|
  have hc : 0 < c := by unfold c; positivity
  have growth (n : ℕ) : 2*mass n ≤ mass (n+2) := by
    cases n with
    | zero => norm_num [mass,block,rule,code]
    | succ n =>
      rw [mass_recur]
      exact le_add_of_nonneg_right (by unfold mass; positivity)
  have bound (k n : ℕ) (hn : 4*k ≤ n) :
      |err l n| ≤ (4/5)^k*c*mass n := by
    induction k generalizing n with
    | zero => simpa [err,mass,c] using abs_defect (slope l) (block n a)
    | succ k ih =>
      obtain ⟨n,rfl⟩ : ∃ n', n=n'+4 := ⟨n-4,by omega⟩
      have A : |2-2*l| ≤ 8/5 := by rw [abs_le]; constructor <;> linarith
      have B : |2*(l^2-2)| ≤ 16/5 := by rw [abs_le]; constructor <;> nlinarith
      rw [err_four (by linarith) he]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,mass_recur (n+1),pow_succ (4/5:ℝ) k,show n+1+1=n+2 by rfl]
      refine (add_le_add (mul_le_mul A (ih (n+1) (by omega)) (abs_nonneg _) (by norm_num))
        (mul_le_mul B (ih n (by omega)) (abs_nonneg _) (by norm_num))).trans ?_
      linarith only [mul_le_mul_of_nonneg_left (growth n) (show 0 ≤ (4/5)^k*c by positivity)]
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ hc) (show (4/5:ℝ)<1 by norm_num)
  have hs (n : ℕ) (hn : 4*k ≤ n) := (bound k n hn).trans
    (mul_le_mul_of_nonneg_right ((lt_div_iff₀ hc).mp hk).le (by unfold mass; positivity))
  refine ⟨2*k,fun x => ?_⟩
  cases x
  · exact hs _ (by omega)
  · rw [block_b]; exact hs _ (by omega)
  · rw [block_c]; exact hs _ (by omega)

lemma defect_initial (m δ C : ℝ) (k : ℕ) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hsmall : ∀ x, |defect m (block k x)| ≤ δ * (block k x).length)
    (hcap : ∀ x, (1 + |m|) * ((block k x).length : ℝ) ≤ C)
    (xs : List Tile) (u : List Bool) (h : u <+: xs.flatMap (block k)) :
    |defect m u| ≤ δ * (u.length : ℝ) + C := by
  induction xs generalizing u with
  | nil =>
    obtain ⟨v, hv⟩ := h
    simp at hv
    simpa [hv.1, defect] using hC
  | cons x xs ih =>
    obtain ⟨v, hv⟩ := h
    rw [List.flatMap_cons] at hv
    rcases List.append_eq_append_iff.mp hv with ⟨t, he, _⟩ | ⟨t, rfl, ht⟩
    · have z : u <+: block k x := ⟨t, he.symm⟩
      refine (abs_defect _ _).trans (le_trans ?_ ((hcap x).trans (le_add_of_nonneg_left (by positivity))))
      gcongr
      exact z.length_le
    · rw [defect_append,List.length_append,Nat.cast_add]
      refine (abs_add_le _ _).trans ?_
      linarith only [add_le_add (hsmall x) (ih t ⟨v,ht.symm⟩)]

lemma either_defect (m : ℝ) (hm : 2 ≤ m) (bit : Bool) (w : List Bool) :
    |(w.length : ℝ) - (if bit then m else m/(m-1))*(w.count bit : ℝ)| ≤ |defect m w| := by
  cases bit
  · simp only [Bool.false_eq_true, if_false]
    have hc : (w.count false : ℝ) + (w.count true : ℝ) = w.length := by
      exact_mod_cast bit_counts w
    have hm₁ : 0 < m-1 := by linarith
    have hdiv : (m-1)*(m/(m-1)) = m := by field_simp
    let z : ℝ := (w.length : ℝ) - m/(m-1)*(w.count false : ℝ)
    have he : (m-1)*z = -defect m w := by
      dsimp only [z]
      rw [mul_sub, ← mul_assoc, hdiv, defect]
      linear_combination -m*hc
    change |z| ≤ _
    calc
      |z| ≤ (m-1)*|z| := by nlinarith [mul_nonneg (show 0 ≤ m-2 by linarith) (abs_nonneg z)]
      _ = |(m-1)*z| := by rw [abs_mul, abs_of_pos hm₁]
      _ = |defect m w| := by rw [he, abs_neg]
  · rfl

lemma uniform_error {l δ : ℝ} (hlo : 176929/100000 ≤ l) (hhi : l ≤ 176930/100000)
    (he : l^3 = 2*l+2) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (odd bit : Bool) (n : ℕ), 0 < n →
      |(position odd bit n : ℝ) - (if bit then slope l else slope l/(slope l-1))*(n : ℝ)| ≤
        δ * (position odd bit n : ℝ) + C := by
  obtain ⟨K,hK⟩ := small_blocks hlo hhi he hδ
  let S : ℝ := (block (2*K) a).length + (block (2*K) b).length + (block (2*K) c).length
  let C : ℝ := (1 + |slope l|)*S
  have hC : 0 ≤ C := by dsimp [C, S]; positivity
  have hs (x : Tile) : (1 + |slope l|)*((block (2*K) x).length : ℝ) ≤ C := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    cases x <;> dsimp [S] <;> linarith [
      Nat.cast_nonneg (α := ℝ) (n := (block (2*K) a).length),
      Nat.cast_nonneg (α := ℝ) (n := (block (2*K) b).length),
      Nat.cast_nonneg (α := ℝ) (n := (block (2*K) c).length)]
  refine ⟨C, hC, ?_⟩
  intro odd bit n hn
  obtain ⟨k,u,v,hk,hcount,hpos⟩ := position_occurs odd bit hn
  obtain ⟨tail,ht⟩ := stage_mono odd (show k ≤ K+k by omega)
  obtain ⟨xs,hx⟩ := stage_decompose odd K k
  have hpre : u ++ [bit] <+: (seed odd :: xs).flatMap (block (2*K)) := by
    refine ⟨v ++ tail, ?_⟩
    rw [List.flatMap_cons, ← hx, ← ht, hk]
    simp [List.append_assoc]
  have hbound := defect_initial (slope l) δ C (2*K) hδ.le hC hK hs _ _ hpre
  have hm : 2 ≤ slope l := by have := (slope_range hlo hhi).1; linarith
  have hbit := (either_defect (slope l) hm bit (u ++ [bit])).trans hbound
  rw [hpos, hcount]
  simpa [List.length_append, List.count_append] using hbit

lemma ratio_limit {l : ℝ} (hlo : 176929/100000 ≤ l) (hhi : l ≤ 176930/100000)
    (he : l^3 = 2*l+2) :
    Filter.Tendsto (ratio true false) Filter.atTop
      (nhds (slope l/(slope l-1))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C,hC,h⟩ := uniform_error hlo hhi he (show 0 < ε/12 by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*C/ε)
  refine ⟨max N 3, ?_⟩
  intro n hn
  have hn₃ : 3 ≤ n := (le_max_right N 3).trans hn
  have hn₀ : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left N 3).trans hn
  have hc : C < (ε/2)*(n : ℝ) := by
    have hd := (div_lt_iff₀ hε).mp (hN.trans_le hnN)
    nlinarith only [hd]
  have hp : (position true false n : ℝ) ≤ 6*(n : ℝ) := by
    have hr : ratio true false n ≤ 6 := (odd_zero_bounds n hn₀).2.trans (by norm_num)
    exact (div_le_iff₀ hnR).mp hr
  let r : ℝ := slope l/(slope l-1)
  have ha : (position true false n : ℝ)/(n : ℝ) - r =
      ((position true false n : ℝ) - r*(n : ℝ))/(n : ℝ) := by field_simp
  change dist (ratio true false n) r < ε
  rw [Real.dist_eq, ratio, ha, abs_div, abs_of_pos hnR, div_lt_iff₀ hnR]
  have hprod := mul_le_mul_of_nonneg_left hp (show 0 ≤ ε/12 by positivity)
  have hb := h true false n hn₀
  change |(position true false n : ℝ) - r*(n : ℝ)| ≤ ε/12*(position true false n : ℝ) + C at hb
  nlinarith only [hc, hprod, hb]

end Proof_S_oeis_a287519

open Proof_S_oeis_a287519 OMA.S_oeis_a287519 in
theorem OMA.solution : type_of% @OMA.S_oeis_a287519.main := by
  obtain ⟨l, hlo, hhi, he⟩ := root_exists
  obtain ⟨hm₁, hm₂⟩ := slope_range hlo hhi
  have hd : 0 < slope l - 1 := by linarith
  refine ⟨slope l / (slope l - 1), ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [le_div_iff₀ hd]; linarith
  · rw [div_lt_iff₀ hd]; linarith
  · simpa using ratio_limit hlo hhi he
  · intro n hn
    obtain ⟨ha, hb⟩ := odd_zero_bounds n hn
    have hz1 : slope l / (slope l - 1) ≤ 1.21 := by rw [div_le_iff₀ hd]; linarith
    have hz0 : 1.20 ≤ slope l / (slope l - 1) := by rw [le_div_iff₀ hd]; linarith
    constructor <;> linarith
