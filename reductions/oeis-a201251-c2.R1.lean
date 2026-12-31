import OMAStatements.S_oeis_a201251_c2

-- Reduction oeis-a201251-c2.R1 of A201251: Record (maximal) gaps between prime septuplets (p, p+2, p+8, p+12, p+14, p+18, p+20).
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a201251_c2_R1

open OMA.S_oeis_a201251_c2

open scoped Classical

-- Require a displacement clearing the sieve only up to (q + 20)^(4/9).
-- The primes below 11 are handled by the step size 210.
def H1 : Prop :=
  ∃ N : ℕ, ∀ q : ℕ, N ≤ q → IsSeptStart q →
    ∃ j : ℕ, 0 < j ∧ 210 * j ≤ q / 2 ∧ 210 * j ≤ (Nat.log 2 q) ^ 8 ∧
      ∀ h ∈ ({0, 2, 8, 12, 14, 18, 20} : Finset ℕ), ∀ d : ℕ,
        d.Prime → 11 ≤ d → d ^ 9 ≤ (q + 20) ^ 4 → (q + h) % d ≠ 210 * j % d

-- Count distinct prime divisors of the full product up to its individual
-- entries' common square root bound. S may be empty in this estimate.
def H2 : Prop :=
  ∃ N : ℕ, ∀ q : ℕ, N ≤ q → IsSeptStart q →
    let H : Finset ℕ := {0, 2, 8, 12, 14, 18, 20}
    let S := (Finset.Ico (max (q / 2) (q - (Nat.log 2 q) ^ 8)) q).filter fun n =>
      n % 210 = 179 ∧ ∀ h ∈ H, (q + 20) ^ 4 < (n + h).minFac ^ 9
    let P := (Finset.Icc 2 (Nat.sqrt (q + 20))).filter fun d =>
      d.Prime ∧ d ∣ ∏ n ∈ S, ∏ h ∈ H, (n + h)
    8 * P.card ≤ 11 * S.card

-- Among the survivors, f counts entries that split into two large primes.
-- Require a lower bound for pairs of these entries relative to singles.
def H3 : Prop :=
  ∃ N : ℕ, ∀ q : ℕ, N ≤ q → IsSeptStart q →
    let H : Finset ℕ := {0, 2, 8, 12, 14, 18, 20}
    let S := (Finset.Ico (max (q / 2) (q - (Nat.log 2 q) ^ 8)) q).filter fun n =>
      n % 210 = 179 ∧ ∀ h ∈ H, (q + 20) ^ 4 < (n + h).minFac ^ 9
    let f := fun n : ℕ => (H.filter fun h =>
      ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ (q + 20) ^ 4 < a ^ 9 ∧ a ≤ b ∧ a * b = n + h).card
    4 * (∑ n ∈ S, f n) ≤ 9 * ∑ n ∈ S, (f n).choose 2

-- Require an upper bound for triples relative to pairs.
def H4 : Prop :=
  ∃ N : ℕ, ∀ q : ℕ, N ≤ q → IsSeptStart q →
    let H : Finset ℕ := {0, 2, 8, 12, 14, 18, 20}
    let S := (Finset.Ico (max (q / 2) (q - (Nat.log 2 q) ^ 8)) q).filter fun n =>
      n % 210 = 179 ∧ ∀ h ∈ H, (q + 20) ^ 4 < (n + h).minFac ^ 9
    let f := fun n : ℕ => (H.filter fun h =>
      ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ (q + 20) ^ 4 < a ^ 9 ∧ a ≤ b ∧ a * b = n + h).card
    5 * (∑ n ∈ S, (f n).choose 3) ≤ 2 * ∑ n ∈ S, (f n).choose 2

lemma absorb_small (N : ℕ) {p q : ℕ} (hq : IsSeptStart q) (h : q ≤ N) :
    (q : ℝ) - p ≤ ((N : ℝ) / Real.log 2 ^ 8) * Real.log q ^ 8 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq.1.two_le
  have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hq'
  calc
    _ ≤ (N : ℝ) := (sub_le_self _ (by positivity)).trans (by exact_mod_cast h)
    _ = ((N : ℝ) / Real.log 2 ^ 8) * Real.log 2 ^ 8 :=
      (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hm 8) (by positivity)

lemma large_start {q : ℕ} (hq : IsSeptStart q) : 7 < q := by
  by_contra! h
  interval_cases q <;> norm_num [IsSeptStart] at hq

lemma avoid_small {n d : ℕ} (hn : n.Prime) (hd : 2 ≤ d) (hlt : d < n) :
    n % d ≠ 0 := by
  intro h
  rcases hn.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega

lemma start_residue {q : ℕ} (hq : IsSeptStart q) : q % 210 = 179 := by
  have hl := large_start hq
  obtain ⟨a,b,c,d,e,f,g⟩ := hq
  have h2 := avoid_small a (show 2 ≤ 2 by decide) (by omega)
  have h3 : q % 3 = 2 := by
    have := avoid_small a (show 2 ≤ 3 by decide) (by omega)
    have h := avoid_small b (show 2 ≤ 3 by decide) (by omega)
    omega
  have h5 : q % 5 = 4 := by
    have ha := avoid_small a (show 2 ≤ 5 by decide) (by omega)
    have hb := avoid_small b (show 2 ≤ 5 by decide) (by omega)
    have hc := avoid_small c (show 2 ≤ 5 by decide) (by omega)
    have he := avoid_small e (show 2 ≤ 5 by decide) (by omega)
    rw [Nat.add_mod] at hb hc he
    clear h2 h3
    omega
  have h7 : q % 7 = 4 := by
    have ha := avoid_small a (show 2 ≤ 7 by decide) (by omega)
    have hb := avoid_small b (show 2 ≤ 7 by decide) (by omega)
    have hc := avoid_small c (show 2 ≤ 7 by decide) (by omega)
    have hd := avoid_small d (show 2 ≤ 7 by decide) (by omega)
    have hf := avoid_small f (show 2 ≤ 7 by decide) (by omega)
    have hg := avoid_small g (show 2 ≤ 7 by decide) (by omega)
    rw [Nat.add_mod] at hb hc hd hf hg
    clear h2 h3 h5
    omega
  omega

lemma start_shift {q : ℕ} (hq : IsSeptStart q) (h : ℕ)
    (hh : h ∈ ({0, 2, 8, 12, 14, 18, 20} : Finset ℕ)) : (q + h).Prime := by
  obtain ⟨a,b,c,d,e,f,g⟩ := hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

lemma wheel_rough {q n j : ℕ} (hq : IsSeptStart q)
    (hn : n + 210 * j = q) (hl : 2 ≤ n)
    (hs : ∀ h ∈ ({0, 2, 8, 12, 14, 18, 20} : Finset ℕ), ∀ d : ℕ,
      d.Prime → 11 ≤ d → d ^ 9 ≤ (q + 20) ^ 4 → (q + h) % d ≠ 210 * j % d) :
    n % 210 = 179 ∧
      ∀ h ∈ ({0, 2, 8, 12, 14, 18, 20} : Finset ℕ), (q + 20) ^ 4 < (n + h).minFac ^ 9 := by
  have hr : n % 210 = 179 := by
    have := start_residue hq
    omega
  refine ⟨hr, ?_⟩
  intro h hh
  by_contra! hsmall
  let d := (n+h).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hdvd : d ∣ n+h := Nat.minFac_dvd _
  have hd11 : 11 ≤ d := by
    by_contra! h10
    have hw : d ∣ 210 := by
      have hdiv : ∀ i : Fin 11, i.val.Prime → i.val ∣ 210 := by decide
      exact hdiv ⟨d, h10⟩ hd
    have hqdiv : d ∣ q + h := by
      rw [show q + h = n + h + 210 * j by omega]
      exact dvd_add hdvd (dvd_mul_of_dvd_left hw j)
    have hlt : d < q + h := by omega
    exact avoid_small (start_shift hq h hh) hd.two_le hlt (Nat.mod_eq_zero_of_dvd hqdiv)
  apply hs h hh d hd hd11 hsmall
  rw [show q + h = n + h + 210 * j by omega, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd,
    zero_add, Nat.mod_mod]

-- Three factors above the sieve threshold would have product greater than Q.
lemma split_rough {x Q : ℕ} (hx : 2 ≤ x) (hu : x ≤ Q)
    (hr : Q ^ 4 < x.minFac ^ 9) (hc : ¬ x.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Q ^ 4 < a ^ 9 ∧ a ≤ b ∧ a * b = x := by
  have hx' : 0 < x := by omega
  have hd := Nat.minFac_prime (show x ≠ 1 by omega)
  have he := Nat.minFac_le_div hx' hc
  have hp := hd.two_le
  have hxq := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  refine ⟨x.minFac, x / x.minFac, hd, ?_, hr, he, hxq⟩
  by_contra hn
  have ht : (x / x.minFac).minFac ∣ x :=
    dvd_trans (Nat.minFac_dvd _) (dvd_of_mul_left_eq _ hxq)
  have hm := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (show x / x.minFac ≠ 1 by omega)).two_le ht
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < x / x.minFac) hn
  have hcube : x.minFac ^ 3 ≤ x := calc
    _ = x.minFac * x.minFac ^ 2 := by ring
    _ ≤ x.minFac * (x / x.minFac) :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hm 2).trans hsq)
    _ = x := hxq
  exact (not_le_of_gt hr) (calc
    x.minFac ^ 9 = (x.minFac ^ 3) ^ 3 := by ring
    _ ≤ Q ^ 3 := Nat.pow_le_pow_left (hcube.trans hu) 3
    _ ≤ Q ^ 4 := Nat.pow_le_pow_right (by omega) (by decide))

-- The cubic vanishes at one, three and four hits. This discounts overlap
-- even when the total number of hits exceeds the number of candidates.
lemma three_hits (t : ℕ) (ht : t ≤ 7) :
    6 + 5 * t.choose 2 ≤ 6 * t + 3 * t.choose 3 + (if t = 0 then 6 else 0) := by
  interval_cases t <;> decide

lemma count_zero (S : Finset ℕ) (f : ℕ → ℕ) (hb : ∀ i ∈ S, f i ≤ 7)
    (h₁ : 8 * (∑ i ∈ S, f i) ≤ 11 * S.card)
    (h₂ : 4 * (∑ i ∈ S, f i) ≤ 9 * ∑ i ∈ S, (f i).choose 2)
    (h₃ : 5 * (∑ i ∈ S, (f i).choose 3) ≤ 2 * ∑ i ∈ S, (f i).choose 2) :
    13 * S.card ≤ 1080 * (S.filter fun i => f i = 0).card := by
  have hs := Finset.sum_le_sum fun i hi => three_hits (f i) (hb i hi)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul] at hs
  linarith

lemma log_scale {q : ℕ} (hq : 0 < q) :
    ((Nat.log 2 q : ℕ) : ℝ) ^ 8 ≤ (1 / Real.log 2 ^ 8) * Real.log q ^ 8 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : (2 : ℝ) ^ Nat.log 2 q ≤ q := by
    exact_mod_cast Nat.pow_log_le_self 2 hq.ne'
  have hu := Real.log_le_log (by positivity) ht
  rw [Real.log_pow] at hu
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hu 8

lemma zero_start {q n : ℕ} (hl : 2 ≤ n) (hu : n < q)
    (hr : ∀ h ∈ ({0, 2, 8, 12, 14, 18, 20} : Finset ℕ), (q + 20) ^ 4 < (n + h).minFac ^ 9)
    (hf : (({0, 2, 8, 12, 14, 18, 20} : Finset ℕ).filter fun h =>
      ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ (q + 20) ^ 4 < a ^ 9 ∧ a ≤ b ∧ a * b = n + h).card = 0) :
    IsSeptStart n := by
  have hall : ∀ h ∈ ({0, 2, 8, 12, 14, 18, 20} : Finset ℕ), (n+h).Prime := by
    intro h hh
    have hh20 : h ≤ 20 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      omega
    by_contra hc
    have hp := split_rough (by omega) (by omega) (hr h hh) hc
    exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨hh, hp⟩⟩)) hf
  exact ⟨by simpa using hall 0 (by decide), hall 2 (by decide), hall 8 (by decide),
    hall 12 (by decide), hall 14 (by decide), hall 18 (by decide), hall 20 (by decide)⟩

-- Eventually every surviving factor exceeds the width of the entire window,
-- including all shifts. Compare the 72nd power of the binary logarithm to q.
lemma factor_scale :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → ((Nat.log 2 q) ^ 8 + 20) ^ 9 ≤ (q + 20) ^ 4 := by
  have ht := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 72
    (show (1 : ℝ) < 2 by norm_num)).bound (show 0 < (1 : ℝ) / 21 ^ 9 by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ht
  refine ⟨2 ^ N + 2, ?_⟩
  intro q hq
  have h₂ : 2 ≤ q := le_trans (Nat.le_add_left _ _) hq
  let b := Nat.log 2 q
  have hb : 1 ≤ b := Nat.log_pos (by decide) (by omega)
  have hr := hN b (Nat.le_log_of_pow_le (by decide) (by omega))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hr
  have he : b ^ 72 * 21 ^ 9 ≤ (2 : ℕ) ^ b := by exact_mod_cast hr
  have hpos : 0 < b ^ 8 := by positivity
  calc
    (b ^ 8 + 20) ^ 9 ≤ (b ^ 8 * 21) ^ 9 := Nat.pow_le_pow_left (by omega) 9
    _ = b ^ 72 * 21 ^ 9 := by rw [mul_pow, ← pow_mul]
    _ ≤ 2 ^ b := he
    _ ≤ q := Nat.pow_log_le_self 2 (by omega)
    _ ≤ (q + 20) ^ 4 := by
      have := Nat.pow_le_pow_right (show 0 < q+20 by omega) (show 1 ≤ 4 by decide)
      rw [pow_one] at this
      omega

lemma one_multiple {x y d W q : ℕ}
    (dx : d ∣ x) (dy : d ∣ y) (hd : W + 20 < d)
    (hlx : q - W ≤ x) (hly : q - W ≤ y)
    (hux : x ≤ q + 20) (huy : y ≤ q + 20) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · have := Nat.le_of_dvd (show 0 < y-x by omega) (Nat.dvd_sub dy dx)
    omega
  · exact h
  · have := Nat.le_of_dvd (show 0 < x-y by omega) (Nat.dvd_sub dx dy)
    omega

-- Send each semiprime entry to its least prime factor. Equal factors force
-- equal entries by spacing, then equal positions and shifts modulo 210.
lemma count_divisors (q : ℕ) (H S : Finset ℕ) (hh : ∀ h ∈ H, h ≤ 20)
    (hs : ∀ n ∈ S, 2 ≤ n ∧ q - (Nat.log 2 q) ^ 8 ≤ n ∧ n < q ∧ n % 210 = 179 ∧
      ∀ h ∈ H, (q + 20) ^ 4 < (n + h).minFac ^ 9)
    (hscale : ((Nat.log 2 q) ^ 8 + 20) ^ 9 ≤ (q + 20) ^ 4) :
    let f := fun n : ℕ => (H.filter fun h =>
      ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ (q + 20) ^ 4 < a ^ 9 ∧ a ≤ b ∧ a * b = n + h).card
    let P := (Finset.Icc 2 (Nat.sqrt (q + 20))).filter fun d =>
      d.Prime ∧ d ∣ ∏ n ∈ S, ∏ h ∈ H, (n + h)
    (∑ n ∈ S, f n) ≤ P.card := by
  let F := fun n : ℕ => H.filter fun h =>
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ (q + 20) ^ 4 < a ^ 9 ∧ a ≤ b ∧ a * b = n + h
  let P := (Finset.Icc 2 (Nat.sqrt (q + 20))).filter fun d =>
    d.Prime ∧ d ∣ ∏ n ∈ S, ∏ h ∈ H, (n + h)
  change (∑ n ∈ S, (F n).card) ≤ P.card
  rw [← Finset.card_sigma (σ := fun _ => ℕ)]
  apply Finset.card_le_card_of_injOn (fun x : Σ _ : ℕ, ℕ => (x.1 + x.2).minFac)
  · rintro ⟨n, h⟩ hm
    obtain ⟨hn, hf⟩ : n ∈ S ∧ h ∈ F n := Finset.mem_sigma.mp hm
    obtain ⟨hH, a, b, ha, _, _, hab, he⟩ := Finset.mem_filter.mp hf
    obtain ⟨hn2, _, hnu, _, _⟩ := hs n hn
    have hh20 := hh h hH
    have hprime := Nat.minFac_prime (show n + h ≠ 1 by omega)
    have hd := Nat.minFac_le_of_dvd ha.two_le (dvd_of_mul_right_eq b he)
    have hle : (n+h).minFac * (n+h).minFac ≤ q+20 :=
      (Nat.mul_le_mul hd (hd.trans hab)).trans (by omega)
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hprime.two_le, Nat.le_sqrt.mpr hle⟩, hprime, ?_⟩
    exact dvd_trans (Nat.minFac_dvd (n+h))
      (dvd_trans (Finset.dvd_prod_of_mem (fun i => n + i) hH)
        (Finset.dvd_prod_of_mem (fun x => ∏ i ∈ H, (x + i)) hn))
  · rintro ⟨n,h⟩ hn ⟨m,k⟩ hm he
    change (n+h).minFac = (m+k).minFac at he
    obtain ⟨hnS, hhF⟩ : n ∈ S ∧ h ∈ F n := Finset.mem_sigma.mp hn
    obtain ⟨hmS, hkF⟩ : m ∈ S ∧ k ∈ F m := Finset.mem_sigma.mp hm
    have hH := (Finset.mem_filter.mp hhF).1
    have kH := (Finset.mem_filter.mp hkF).1
    obtain ⟨_, hnl, hnu, hnr, hrough⟩ := hs n hnS
    obtain ⟨_, hml, hmu, hmr, _⟩ := hs m hmS
    have hh20 := hh h hH
    have hk20 := hh k kH
    have hd : (Nat.log 2 q) ^ 8 + 20 < (n+h).minFac := by
      by_contra! hle
      exact (hrough h hH).not_ge ((Nat.pow_le_pow_left hle 9).trans hscale)
    have hdk : (n+h).minFac ∣ m+k := he.symm ▸ Nat.minFac_dvd (m+k)
    have heq := one_multiple (q := q) (Nat.minFac_dvd _) hdk hd
      (by omega) (by omega) (by omega) (by omega)
    have hnm : n = m := by omega
    have hhk : h = k := by omega
    subst m k
    rfl

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a201251_c2.main := by
  intro h1 h2 h3 h4
  obtain ⟨N₁, h₁⟩ := h1
  obtain ⟨N₂, h₂⟩ := h2
  obtain ⟨N₃, h₃⟩ := h3
  obtain ⟨N₄, h₄⟩ := h4
  obtain ⟨N₀, h₀⟩ := factor_scale
  let N := max N₀ (max (max N₁ N₂) (max N₃ N₄))
  refine ⟨max ((N : ℝ) / Real.log 2 ^ 8) (1 / Real.log 2 ^ 8), ?_⟩
  intro p q _hp hq _hpq hgap
  by_cases hsmall : q ≤ N
  · exact (absorb_small N hq hsmall).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hN : max N₀ (max (max N₁ N₂) (max N₃ N₄)) < q := Nat.lt_of_not_le hsmall
  have hq7 := large_start hq
  let H : Finset ℕ := {0, 2, 8, 12, 14, 18, 20}
  let S := (Finset.Ico (max (q / 2) (q - (Nat.log 2 q) ^ 8)) q).filter fun n =>
    n % 210 = 179 ∧ ∀ h ∈ H, (q + 20) ^ 4 < (n + h).minFac ^ 9
  let f := fun n : ℕ => (H.filter fun h =>
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ (q + 20) ^ 4 < a ^ 9 ∧ a ≤ b ∧ a * b = n + h).card
  have hpos : 0 < S.card := by
    obtain ⟨j, hj, hjq, hjl, hscreen⟩ := h₁ q (by omega) hq
    let n := q - 210 * j
    have hn : n + 210 * j = q := Nat.sub_add_cancel (by omega)
    have hr := wheel_rough hq hn (by omega) hscreen
    exact Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨max_le (by omega) (by omega), by omega⟩, hr⟩⟩
  have hb : ∀ n ∈ S, f n ≤ 7 := by
    intro n _
    exact (Finset.card_filter_le H _).trans (show H.card ≤ 7 by decide)
  have hh : ∀ h ∈ H, h ≤ 20 := by
    intro h hH
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hH
    omega
  have hs : ∀ n ∈ S, 2 ≤ n ∧ q - (Nat.log 2 q) ^ 8 ≤ n ∧ n < q ∧ n % 210 = 179 ∧
      ∀ h ∈ H, (q + 20) ^ 4 < (n + h).minFac ^ 9 := by
    intro n hn
    obtain ⟨hI, hrest⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hI
    exact ⟨by omega, by omega, hu, hrest⟩
  have hdiv := count_divisors q H S hh hs (h₀ q (by omega))
  have hfirst : 8 * (∑ n ∈ S, f n) ≤ 11 * S.card :=
    (Nat.mul_le_mul_left 8 hdiv).trans (h₂ q (by omega) hq)
  have hz := count_zero S f hb hfirst (h₃ q (by omega) hq) (h₄ q (by omega) hq)
  have hex : 0 < (S.filter fun n => f n = 0).card := by omega
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hex
  obtain ⟨hnS, hzero⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn2, hnl, hnu, _, hr⟩ := hs n hnS
  have hnprime := zero_start hn2 hnu hr hzero
  have hnp : n ≤ p := le_of_not_gt (fun h => hgap n h hnu hnprime)
  have hqp : q ≤ p + (Nat.log 2 q) ^ 8 := by omega
  calc
    _ ≤ ((Nat.log 2 q : ℕ) : ℝ) ^ 8 := by
      rw [sub_le_iff_le_add']
      exact_mod_cast hqp
    _ ≤ _ := (log_scale hq.1.pos).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end OMA.R_oeis_a201251_c2_R1
