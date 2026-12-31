import OMAStatements.S_mo_199245_c2

/-!
# Proof for `mo-199245-c2`

Proves all four conjuncts of `OMA.S_mo_199245_c2.main`:
1. Boundedness of `{p : ℂ × ℂ | f^[n] p = p}` for every `n >= 1` by an
   elementary escape argument:
   - Points with `‖x‖ >= 4` and `‖y‖ >= 4` remain in that region with
     `min ‖x‖ ‖y‖` increasing by at least `1` each step, hence cannot be
     periodic.
   - Consequently no periodic point satisfies `7/4 <= ‖x‖` and `12 <= ‖y‖`.
   - With `B 0 = 18` and `B (j + 1) = (B j)^2 + 2`, any periodic point with
     `max ‖x‖ ‖y‖ > B n` satisfies `max ‖x_k‖ ‖y_k‖ > 18` along its entire
     orbit.
   - On such an orbit, the potential
     `psi (x, y) = if 18 < ‖y‖ then 3 * ‖y‖ else ‖x‖` strictly increases at
     every step, contradicting periodicity.
2. For `g(x, y) = (x y - 2, y^2 - 2)` and `y = 2 cos(2 pi k / 7)` (`k = 1, 2, 3`),
   `y^3 + y^2 - 2 y - 1 = 0` (from `zeta^7 = 1`, `zeta != 1`), which gives
   `g^[3] (x, y) = (x, y)` for all `x : ℂ`.
3. Taking `k = 1` and arbitrary `x : ℂ` shows `{p | g^[3] p = p}` is unbounded.
4. Fixed points of `f` are `(2, 2)` and `(-1, -1)` by factoring
   `(y - 2) * (y + 1) * (y + 1) = 0`.

Source: https://mathoverflow.net/questions/199245
Credit: @yhay81
-/

namespace OMA.P_mo_199245_c2

open OMA.S_mo_199245_c2

private def B : ℕ → ℝ
  | 0 => 18
  | j + 1 => (B j) ^ 2 + 2

private lemma B_ge_18 (j : ℕ) : 18 ≤ B j := by
  induction j with
  | zero => simp [B]
  | succ j ih =>
    simp only [B]
    nlinarith

private lemma B_mono {i j : ℕ} (h : i ≤ j) : B i ≤ B j := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hm : 18 ≤ B m := B_ge_18 m
    have hstep : B m ≤ B (m + 1) := by simp only [B]; nlinarith
    exact ih.trans hstep

private lemma norm_sub_two_ge (z : ℂ) : ‖z‖ - 2 ≤ ‖z - 2‖ := by
  have h := norm_sub_norm_le z (2 : ℂ)
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  linarith

private lemma norm_two_sub_ge (z : ℂ) : 2 - ‖z‖ ≤ ‖z - 2‖ := by
  have h := norm_sub_norm_le (2 : ℂ) z
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [norm_sub_rev] at h
  linarith

private lemma norm_sub_two_le (z : ℂ) : ‖z - 2‖ ≤ ‖z‖ + 2 := by
  have h := norm_sub_le z (2 : ℂ)
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  linarith

private lemma f_step_both_big {p : ℂ × ℂ} (h1 : 4 ≤ ‖p.1‖) (h2 : 4 ≤ ‖p.2‖) :
    4 ≤ ‖(f p).1‖ ∧ 4 ≤ ‖(f p).2‖ ∧ min ‖p.1‖ ‖p.2‖ + 1 ≤ min ‖(f p).1‖ ‖(f p).2‖ := by
  have hfst : ‖p.2‖ ^ 2 - 2 ≤ ‖(f p).1‖ := by
    have := norm_sub_two_ge (p.2 ^ 2)
    simpa [f, norm_pow] using this
  have hsnd : ‖p.1‖ * ‖p.2‖ - 2 ≤ ‖(f p).2‖ := by
    have := norm_sub_two_ge (p.1 * p.2)
    simpa [f, norm_mul] using this
  have hm1 : min ‖p.1‖ ‖p.2‖ ≤ ‖p.1‖ := min_le_left _ _
  have hm2 : min ‖p.1‖ ‖p.2‖ ≤ ‖p.2‖ := min_le_right _ _
  refine ⟨by nlinarith, by nlinarith, le_min ?_ ?_⟩ <;> nlinarith

private lemma not_both_big_of_periodic {n : ℕ} (hn : 1 ≤ n) {p : ℂ × ℂ} (hp : f^[n] p = p) :
    ¬ (4 ≤ ‖p.1‖ ∧ 4 ≤ ‖p.2‖) := by
  rintro ⟨h1, h2⟩
  have hiter : ∀ k : ℕ, 4 ≤ ‖(f^[k] p).1‖ ∧ 4 ≤ ‖(f^[k] p).2‖ ∧
      min ‖p.1‖ ‖p.2‖ + (k : ℝ) ≤ min ‖(f^[k] p).1‖ ‖(f^[k] p).2‖ := by
    intro k
    induction k with
    | zero => simp [h1, h2]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨ha, hb, hc⟩ := f_step_both_big ih.1 ih.2.1
      refine ⟨ha, hb, ?_⟩
      push_cast
      linarith
  have hn' := (hiter n).2.2
  rw [hp] at hn'
  have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma not_large_pair_of_periodic {n : ℕ} (hn : 1 ≤ n) {p : ℂ × ℂ} (hp : f^[n] p = p)
    (h1 : (7 : ℝ) / 4 ≤ ‖p.1‖) (h2 : 12 ≤ ‖p.2‖) : False := by
  have hper : f^[n] (f p) = f p := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hp]
  apply not_both_big_of_periodic hn hper
  have hfst : ‖p.2‖ ^ 2 - 2 ≤ ‖(f p).1‖ := by
    have := norm_sub_two_ge (p.2 ^ 2)
    simpa [f, norm_pow] using this
  have hsnd : ‖p.1‖ * ‖p.2‖ - 2 ≤ ‖(f p).2‖ := by
    have := norm_sub_two_ge (p.1 * p.2)
    simpa [f, norm_mul] using this
  exact ⟨by nlinarith, by nlinarith⟩

private lemma f_step_bound {p : ℂ × ℂ} {M : ℝ} (h1 : ‖p.1‖ ≤ M) (h2 : ‖p.2‖ ≤ M) :
    ‖(f p).1‖ ≤ M ^ 2 + 2 ∧ ‖(f p).2‖ ≤ M ^ 2 + 2 := by
  have hM : 0 ≤ M := (norm_nonneg p.1).trans h1
  have hfst : ‖(f p).1‖ ≤ ‖p.2‖ ^ 2 + 2 := by
    have := norm_sub_two_le (p.2 ^ 2)
    simpa [f, norm_pow] using this
  have hsnd : ‖(f p).2‖ ≤ ‖p.1‖ * ‖p.2‖ + 2 := by
    have := norm_sub_two_le (p.1 * p.2)
    simpa [f, norm_mul] using this
  have hp1 : 0 ≤ ‖p.1‖ := norm_nonneg _
  have hp2 : 0 ≤ ‖p.2‖ := norm_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

private lemma orbit_bounded {n : ℕ} (hn : 1 ≤ n) {p : ℂ × ℂ} (hp : f^[n] p = p) :
    ‖p.1‖ ≤ B n ∧ ‖p.2‖ ≤ B n := by
  have hper : ∀ k : ℕ, f^[n] (f^[k] p) = f^[k] p := fun k => by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hp]
  by_contra hbig
  have hgt : ∀ k : ℕ, 18 < max ‖(f^[k] p).1‖ ‖(f^[k] p).2‖ := by
    intro k
    by_contra hle
    push Not at hle
    have h1 : ‖(f^[k] p).1‖ ≤ B 0 := (le_max_left _ _).trans hle
    have h2 : ‖(f^[k] p).2‖ ≤ B 0 := (le_max_right _ _).trans hle
    have hgrow : ∀ m : ℕ, ‖(f^[m] (f^[k] p)).1‖ ≤ B m ∧ ‖(f^[m] (f^[k] p)).2‖ ≤ B m := by
      intro m
      induction m with
      | zero => exact ⟨h1, h2⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        simpa [B] using f_step_bound ih.1 ih.2
    let r := (n - k % n) % n
    have hr_le : r ≤ n := (Nat.mod_lt _ hn).le
    have hadd_mod : (r + k) % n = 0 := by
      have hk : k % n < n := Nat.mod_lt _ hn
      dsimp only [r]
      rw [Nat.add_mod, Nat.mod_mod]
      by_cases h0 : k % n = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : n - k % n < n)]
        rw [show n - k % n + k % n = n by omega, Nat.mod_self]
    have hdiv : n ∣ r + k := Nat.dvd_of_mod_eq_zero hadd_mod
    obtain ⟨q, hq⟩ := hdiv
    have hiter_p : ∀ q' : ℕ, f^[n * q'] p = p := fun q' => by
      induction q' with
      | zero => simp
      | succ q' ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, hp, ih]
    have heq : f^[r] (f^[k] p) = p := by
      rw [← Function.iterate_add_apply, hq, hiter_p]
    have hbd := hgrow r
    rw [heq] at hbd
    exact hbig ⟨hbd.1.trans (B_mono hr_le), hbd.2.trans (B_mono hr_le)⟩
  let psi : ℂ × ℂ → ℝ := fun q => if 18 < ‖q.2‖ then 3 * ‖q.2‖ else ‖q.1‖
  have hstep : ∀ k : ℕ, psi (f^[k] p) < psi (f^[k + 1] p) := by
    intro k
    rw [Function.iterate_succ_apply']
    set q := f^[k] p
    have hq_per : f^[n] q = q := hper k
    have hfq_per : f^[n] (f q) = f q := by have := hper (k + 1); rwa [Function.iterate_succ_apply'] at this
    have hq_gt : 18 < max ‖q.1‖ ‖q.2‖ := hgt k
    have hfq_gt : 18 < max ‖(f q).1‖ ‖(f q).2‖ := by
      have := hgt (k + 1)
      rwa [Function.iterate_succ_apply'] at this
    by_cases hy : 18 < ‖q.2‖
    · have hfx : ‖q.2‖ ^ 2 - 2 ≤ ‖(f q).1‖ := by
        have := norm_sub_two_ge (q.2 ^ 2)
        simpa [f, norm_pow] using this
      have hfx_gt : 3 * ‖q.2‖ < ‖(f q).1‖ := by nlinarith
      have hfx_ge4 : 4 ≤ ‖(f q).1‖ := by nlinarith
      have hfy_lt4 : ‖(f q).2‖ < 4 := by
        by_contra h
        push Not at h
        exact not_both_big_of_periodic hn hfq_per ⟨hfx_ge4, h⟩
      have hfy_n18 : ¬ 18 < ‖(f q).2‖ := by linarith
      simp only [psi, if_pos hy, if_neg hfy_n18]
      exact hfx_gt
    · have hx : 18 < ‖q.1‖ := by
        rcases lt_max_iff.mp hq_gt with h | h
        · exact h
        · exact absurd h hy
      have hy_lt4 : ‖q.2‖ < 4 := by
        by_contra h
        push Not at h
        exact not_both_big_of_periodic hn hq_per ⟨by linarith, h⟩
      have hfx_le18 : ‖(f q).1‖ ≤ 18 := by
        have := norm_sub_two_le (q.2 ^ 2)
        have h1 : ‖(f q).1‖ ≤ ‖q.2‖ ^ 2 + 2 := by simpa [f, norm_pow] using this
        have h2 : 0 ≤ ‖q.2‖ := norm_nonneg _
        nlinarith
      have hfy_gt18 : 18 < ‖(f q).2‖ := by
        rcases lt_max_iff.mp hfq_gt with h | h
        · linarith
        · exact h
      have hfx_lt : ‖(f q).1‖ < (7 : ℝ) / 4 := by
        by_contra h
        push Not at h
        exact not_large_pair_of_periodic hn hfq_per h (by linarith)
      have hy2_ge : 2 - ‖q.2‖ ^ 2 ≤ ‖(f q).1‖ := by
        have := norm_two_sub_ge (q.2 ^ 2)
        simpa [f, norm_pow] using this
      have hy_gt_half : (1 : ℝ) / 2 < ‖q.2‖ := by
        have h0 : 0 ≤ ‖q.2‖ := norm_nonneg _
        nlinarith
      have hfy_ge : ‖q.1‖ * ‖q.2‖ - 2 ≤ ‖(f q).2‖ := by
        have := norm_sub_two_ge (q.1 * q.2)
        simpa [f, norm_mul] using this
      simp only [psi, if_neg hy, if_pos hfy_gt18]
      nlinarith
  have hlt : ∀ m : ℕ, 1 ≤ m → psi p < psi (f^[m] p) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simpa using hstep 0
      · exact (ih (by omega)).trans (hstep m)
  have hcontr := hlt n hn
  rw [hp] at hcontr
  exact lt_irrefl _ hcontr

private lemma f_bounded (n : ℕ) (hn : 1 ≤ n) :
    Bornology.IsBounded {p : ℂ × ℂ | f^[n] p = p} := by
  refine isBounded_iff_forall_norm_le.mpr ⟨B n, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := orbit_bounded hn hp
  change max ‖p.1‖ ‖p.2‖ ≤ B n
  exact max_le h1 h2

private lemma two_cos_seven_cubic (k : ℕ) (hk : k ∈ ({1, 2, 3} : Set ℕ)) :
    let y : ℝ := 2 * Real.cos (2 * Real.pi * (k : ℝ) / 7)
    y ^ 3 + y ^ 2 - 2 * y - 1 = 0 := by
  intro y
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / 7
  have h7θ : Real.cos (7 * θ) = 1 := by
    have : 7 * θ = (k : ℝ) * (2 * Real.pi) := by dsimp [θ]; ring
    rw [this, Real.cos_nat_mul_two_pi]
  have hcos_ne : Real.cos θ ≠ 1 := by
    intro hcos1
    have hsin : Real.sin θ = 0 := by
      have := Real.sin_sq_add_cos_sq θ
      nlinarith
    rcases hk with rfl | rfl | rfl <;>
    · have hpos : 0 < θ := by dsimp [θ]; positivity
      have hlt : θ < Real.pi := by dsimp [θ]; linarith [Real.pi_pos]
      exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt) hsin
  -- Chebyshev: cos(3θ) = 4c^3 - 3c, cos(4θ) = 8c^4 - 8c^2 + 1, and cos(4θ) = cos(3θ) since 7θ = 2πk
  have heq43 : Real.cos (4 * θ) = Real.cos (3 * θ) := by
    have : 4 * θ = (k : ℝ) * (2 * Real.pi) - 3 * θ := by dsimp [θ]; ring
    rw [this, Real.cos_sub, Real.cos_nat_mul_two_pi, show Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 by rw [show (k : ℝ) * (2 * Real.pi) = ((2 * (k : ℤ) : ℤ) : ℝ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi]]
    ring
  have hc2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hc3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
  have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
  rw [hc4, hc2, hc3] at heq43
  have hfac : (Real.cos θ - 1) * (8 * Real.cos θ ^ 3 + 4 * Real.cos θ ^ 2 - 4 * Real.cos θ - 1) = 0 := by
    linarith
  have hcub : 8 * Real.cos θ ^ 3 + 4 * Real.cos θ ^ 2 - 4 * Real.cos θ - 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hcos_ne)
  dsimp only [y]
  linear_combination hcub

private lemma g_three_periodic (x : ℂ) (k : ℕ) (hk : k ∈ ({1, 2, 3} : Set ℕ)) :
    g^[3] (x, (2 * Real.cos (2 * Real.pi * (k : ℝ) / 7) : ℂ)) =
      (x, (2 * Real.cos (2 * Real.pi * (k : ℝ) / 7) : ℂ)) := by
  have hreal := two_cos_seven_cubic k hk
  have hy : (2 * (Real.cos (2 * Real.pi * (k : ℝ) / 7) : ℂ)) ^ 3 +
      (2 * (Real.cos (2 * Real.pi * (k : ℝ) / 7) : ℂ)) ^ 2 -
      2 * (2 * (Real.cos (2 * Real.pi * (k : ℝ) / 7) : ℂ)) - 1 = 0 := by
    have := congrArg (fun t : ℝ => (t : ℂ)) hreal
    push_cast at this
    simpa using this
  set y : ℂ := 2 * (Real.cos (2 * Real.pi * (k : ℝ) / 7) : ℂ)
  change g (g (g (x, y))) = (x, y)
  simp only [g]
  apply Prod.ext
  · linear_combination (x * (1 + 2 * y + -3 * y ^ 2 + -1 * y ^ 3 + 1 * y ^ 4) + (-2 + 4 * y + 2 * y ^ 2 + -2 * y ^ 3)) * hy
  · linear_combination (-2 + 5 * y + 4 * y ^ 2 + -5 * y ^ 3 + -1 * y ^ 4 + 1 * y ^ 5) * hy

private lemma g_unbounded : ¬ Bornology.IsBounded {p : ℂ × ℂ | g^[3] p = p} := by
  intro hb
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  let x : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
  have hp : g^[3] (x, (2 * Real.cos (2 * Real.pi * (1 : ℝ) / 7) : ℂ)) =
      (x, (2 * Real.cos (2 * Real.pi * (1 : ℝ) / 7) : ℂ)) :=
    by simpa using g_three_periodic x 1 (by simp)
  have hle := hR _ hp
  have hx : ‖x‖ ≤ R := (le_max_left _ _).trans hle
  have hx_eq : ‖x‖ = max R 0 + 1 := by
    dsimp only [x]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith [le_max_left R 0]

private lemma fixed_pts (x y : ℂ) :
    (y ^ 2 - 2 = x ∧ x * y - 2 = y) ↔ (x = 2 ∧ y = 2) ∨ (x = -1 ∧ y = -1) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hfac : (y - 2) * (y + 1) ^ 2 = 0 := by linear_combination h2 + y * h1
    rcases mul_eq_zero.mp hfac with h | h
    · have hy : y = 2 := by linear_combination h
      exact Or.inl ⟨by linear_combination -h1 + (y + 2) * hy, hy⟩
    · have hy : y = -1 := by
        have := eq_zero_of_pow_eq_zero h
        linear_combination this
      exact Or.inr ⟨by linear_combination -h1 + (y - 1) * hy, hy⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

end OMA.P_mo_199245_c2

theorem OMA.solution : type_of% @OMA.S_mo_199245_c2.main :=
  ⟨OMA.P_mo_199245_c2.f_bounded,
   OMA.P_mo_199245_c2.g_three_periodic,
   OMA.P_mo_199245_c2.g_unbounded,
   OMA.P_mo_199245_c2.fixed_pts⟩
