import OMAStatements.S_mo_416727

-- A synthetic datum of level 4: Satake squares are fifth roots of unity, and the symmetric square L-function is a genuine
-- convergent Euler product, equal to the Dirichlet series of a Dirichlet convolution of three completely multiplicative functions.

open OMA.S_mo_416727 Complex LSeries

noncomputable def G (f : ℕ → ℂ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else (n.primeFactorsList.map f).prod
  map_zero' := rfl
  map_one' := by simp
  map_mul' m n := by
    by_cases h : m = 0
    · simp [h]
    by_cases k : n = 0
    · simp [k]
    simp [h, k, ((Nat.perm_primeFactorsList_mul h k).map f).prod_eq]

lemma gp f {p : ℕ} (h : p.Prime) : G f p = f p := by
  simp [G, h.ne_zero, Nat.primeFactorsList_prime h]

lemma dl {a s v} (h : a 0 = 0) (H : LSeriesHasSum a s v) :
    HasSum (fun n : ℕ => a n * n ^ (-s)) v :=
  funext (term_def₀ h s) ▸ H

lemma E {f} (b : ∀ n, ‖f n‖ ≤ 1) {s} (hs : 1 < s.re) :
    LSeriesHasSum (G f) s (LSeries (G f) s) ∧ LSeries (G f) s ≠ 0 ∧
    HasProd (fun p : ℕ => if p.Prime then (1 - f p * p ^ (-s))⁻¹ else 1) (LSeries (G f) s) := by
  have k := LSeriesSummable_of_bounded_of_one_lt_re (f := G f) (m := 1) (fun n _ => by
    induction n using Nat.recOnMul with
    | zero => simp
    | one => simp
    | prime p h => exact gp f h ▸ b p
    | mul => 
      rw [map_mul, norm_mul]
      apply mul_le_one₀ <;> simp_all) hs
  obtain ⟨g, h⟩ : ∃ g : ℕ →*₀ ℂ, g = term (G f) s := ⟨G f * riemannZetaSummandHom (ne_zero_of_one_lt_re hs), (funext (term_def₀ rfl s)).symm⟩
  have K : Summable fun n => ‖g n‖ := h ▸ k.norm
  refine ⟨k.LSeriesHasSum, ?_⟩
  rw [LSeries, ← h]
  constructor
  · rw [← EulerProduct.exp_tsum_primes_log_eq_tsum K]
    exact exp_ne_zero _
  · convert (hasProd_subtype_iff_mulIndicator (f := fun p => (1 - g p)⁻¹) (s := {p | p.Prime})).1 (EulerProduct.eulerProduct_completely_multiplicative_hasProd K) with p
    by_cases l : p.Prime <;> simp [l, h, term_def₀, gp]

lemma cv (a b : ℕ → ℂ) {p : ℕ} (hp : p.Prime) : convolution a b p = a 1 * b p + a p * b 1 := by
  simp only [convolution_def]
  rw [Nat.sum_divisorsAntidiagonal (fun i j => a i * b j), hp.sum_divisors]
  simp [hp.pos, add_comm]

lemma cc : ∃ X : DirichletCharacter ℂ 4, X ≠ 1 ∧ ∀ n : ℕ, X n ^ 2 = if n.Coprime 4 then 1 else 0 := by
  refine ⟨ZMod.χ₄.ringHomComp (Int.castRingHom ℂ), (MulChar.ringHomComp_ne_one_iff Int.cast_injective).2 (MulChar.ne_one_iff.2 ⟨-1, by decide⟩), fun n => ?_⟩
  simp only [← ZMod.isUnit_iff_coprime]
  change (ZMod.χ₄ n : ℂ) ^ 2 = _
  exact_mod_cast (by decide : ∀ z : ZMod 4, ZMod.χ₄ z ^ 2 = if IsUnit z then 1 else 0) n

lemma ww : ∃ w : ℂ, w ^ 5 = 1 ∧ 1 + w + w ^ 2 + w ^ 3 + w ^ 4 = 0 :=
  have h := isPrimitiveRoot_exp 5 (by simp)
  ⟨_, h.pow_eq_one, by simpa [Finset.sum_range_succ] using h.geom_sum_eq_zero (by simp)⟩

theorem wit : ∃ D : SymSquareData, ¬Squarefree D.N ∧ IsPrincipalChi D := by
  obtain ⟨w, h5, hw⟩ := ww
  obtain ⟨X, x1, c⟩ := cc
  have x (n : ℕ) (h : ¬n.Coprime 4) : X n = 0 := by simpa [h] using c n
  have x2 : X 2 = 0 := x 2 (by decide)
  have x0 : X 0 = 0 := by simpa using x 0 (by decide)
  have v {p : ℕ} (hp : p.Prime) (h : ¬p ∣ 4) : p ≠ 2 ∧ X p ^ 2 = 1 := ⟨by rintro rfl; simp at h, (c p).trans (if_pos (hp.coprime_iff_not_dvd.2 h))⟩
  have hs : ¬ Squarefree 4 := fun h => by simpa using h 2 ⟨1, rfl⟩
  let a : ℕ → ℂ := (1 + w + w ^ 4) • delta - (w + w ^ 4) • fun n : ℕ => X n
  have hA {s : ℂ} (hs : 1 < s.re) := dl (by simp [delta, x0]) ((LSeriesHasSum.smul (1 + w + w ^ 4) ((hasSum_ite_eq 1 1).congr_fun (term_delta s))).sub (.smul (w + w ^ 4) (X.LFunction_eq_LSeries hs ▸ (X.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum)))
  let K (c b : ℂ) (p : ℕ) := if p = 2 then b else c
  let P b s := LSeries (G (K (w ^ 2) 0)) s * LSeries (G (K 1 b)) s * LSeries (G (K (w ^ 3) 0)) s
  have q {b c} (hb : ‖b‖ ≤ 1) (h : ‖c‖ ≤ 1) {s} := E (f := K c b) (s := s) fun n => by
    dsimp [K]
    split_ifs <;> assumption
  have r j {s} := q (s := s) (b := 0) (by simp) (c := w ^ j) (by simp [norm_eq_one_of_pow_eq_one h5])
  obtain ⟨b, hb, B, h4⟩ : ∃ b, (b = 0 ∨ b = 1) ∧ ‖b‖ ≤ 1 ∧ P b 2 ≠ dirichletSeries (fun n => (X n ^ 2) ^ 2) (2 * 2) *
        dirichletSeries (fun n => a (n ^ 2)) 2 := by
    by_contra! H
    have h : 1 < re 2 := by norm_num
    have o := @q 0 1 (by simp) (by simp) _ h
    have := (@q 1 1 (by simp) (by simp) _ h).2.2.unique ((o.2.2.mul (hasProd_ite_eq 2 (4 / 3))).congr_fun fun p => ?_)
    · apply o.2.1
      linear_combination 3 * mul_left_cancel₀ (r 2 h).2.1 (mul_right_cancel₀ (r 3 h).2.1 ((H 1 (by simp) (by simp)).trans (H 0 (by simp) (by simp)).symm)) - 3 * this
    · by_cases h : p = 2 <;> simp [K, h, Nat.prime_two]
      norm_num [cpow_neg]
  exact ⟨{
    weight := 1, weight_pos := by decide, N := 4, N_pos := by decide
    chi := fun n => X n ^ 2
    chi_mul := by simp [mul_pow]
    chi_periodic := fun a b h => by rw [(ZMod.natCast_eq_natCast_iff' a b 4).2 h]
    chi_eq_zero_of_not_coprime := fun n h => by simp [x n h]
    chi_ne_zero_of_coprime := fun n h => by simp [c, h]
    lam := a, lam_zero := by simp [a, x0, delta], lam_one := by simp [a, delta]
    alpha := fun p => - w * X p, beta := fun p => - w ^ 4 * X p
    satake_add := fun p hp hd => by simp [a, delta, hp.ne_one]; ring
    satake_mul := fun p hp hd => by linear_combination X p ^ 2 * h5
    lam_sq_prime := fun p hp hd => by
      simp [a, delta, hp.ne_one]
      linear_combination -X p ^ 2 * (hw + w ^ 3 * h5)
    summable_lam := fun s hs => (hA hs).summable
    entire_continuation := ⟨_, ((X.differentiable_LFunction x1).const_mul _).const_sub _, fun s hs => (hA hs).tsum_eq.symm⟩
    locFac := fun p s => (1 - K (w ^ 2) 0 p * p ^ (-s))⁻¹ * (1 - K 1 b p * p ^ (-s))⁻¹ * (1 - K (w ^ 3) 0 p * p ^ (-s))⁻¹
    locFac_unramified := fun p s hp hd => by
      simp [K, v hp hd, mul_pow, ← pow_mul, show w ^ 8 = w ^ 3 by linear_combination w ^ 3 * h5]
    symSqL := P b
    symSqL_euler := fun s hs => ((((r 2 hs).2.2.mul (q B (by simp) hs).2.2).mul (r 3 hs).2.2).congr_fun fun p => by
      split_ifs <;> simp).tprod_eq.symm
    locFac_of_squarefree := fun h => (hs h).elim
    series_of_squarefree := fun h => (hs h).elim
    locFac_ne_of_not_squarefree := fun _ => ⟨2, Nat.prime_two, by decide, fun r hr => by
      simp [a, x2, delta, show r ≠ 0 by omega], 2, by norm_num, by
      obtain rfl | rfl := hb <;> norm_num [K, cpow_neg, show (2:ℂ)+1 = (3:ℕ) by norm_num, cpow_natCast]⟩
    series_ne_of_not_squarefree := fun _ => ⟨2, by norm_num, h4⟩
    exists_symSq_coeffs := ⟨convolution (convolution (G (K (w ^ 2) 0)) (G (K 1 b))) (G (K (w ^ 3) 0)), fun s hs => (dl (convolution_map_zero _ _) (((r 2 hs).1.convolution (q B (by simp) hs).1).convolution (r 3 hs).1)).tsum_eq.symm, fun p hp hd => by
      simp only [cv _ _ hp]
      simp [a, hp, gp, K, v hp hd, delta, hp.ne_one, convolution_def]
      linear_combination hw⟩
    }, hs, c⟩

theorem OMA.solution : type_of% @OMA.S_mo_416727.main := by
  obtain ⟨D, h, c⟩ := wit
  obtain ⟨p, i, j, _, k⟩ := D.locFac_ne_of_not_squarefree h
  exact ⟨⟨D, h, c, p, i, j, k⟩, ⟨D, h, D.series_ne_of_not_squarefree h⟩, (·.exists_symSq_coeffs)⟩
