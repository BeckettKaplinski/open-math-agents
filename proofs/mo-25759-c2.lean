import OMAStatements.S_mo_25759_c2
import Mathlib

/-!
Proof. Necessity: compare the ratings t and −t for the group B, with 0 for all others. Only the games across the cut have different laws.
The affinity Σ √(P P') is a product with a factor 1/cosh(t/2) ≥ exp(−t²/8) for each of these games. If an estimator were accurate for both,
the square of the affinity would be at most 3/4.
Sufficiency: estimate each win probability in the chain by its frequency, cut off to the possible range, take the log-odds and add. The mean
error of a frequency is at most 1/(2√m), and the log-odds are Lipschitz with constant 4 exp(R) in the range.
-/

namespace OMA.MO25759

open OMA.S_mo_25759_c2 Finset
open scoped Classical

lemma win_pos (d : ℝ) : 0 < win d := by unfold win; positivity

lemma win_neg (d : ℝ) : win (-d) = 1 - win d := by
  unfold win
  rw [neg_neg, Real.exp_neg]
  have := Real.exp_pos d
  field_simp
  ring

lemma win_lt (d : ℝ) : win d < 1 := by have := win_pos (-d); rw [win_neg] at this; linarith

lemma win_mono {d e : ℝ} (h : d ≤ e) : win d ≤ win e := by
  unfold win
  have := Real.exp_le_exp.2 (neg_le_neg h)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

section
variable {V Γ : Type} [Fintype Γ] (a b : Γ → V)

/-- One factor of the probability. -/
noncomputable def w (s : V → ℝ) (g : Γ) (c : Bool) : ℝ := if c then win (s (a g) - s (b g)) else win (s (b g) - s (a g))

lemma w_pos (s : V → ℝ) (g : Γ) (c : Bool) : 0 < w a b s g c := by unfold w; split_ifs <;> exact win_pos _

lemma w_sum (s : V → ℝ) (g : Γ) : ∑ c, w a b s g c = 1 := by
  simp only [Fintype.sum_bool, w, if_true, Bool.false_eq_true, if_false]
  rw [show s (b g) - s (a g) = -(s (a g) - s (b g)) by ring, win_neg]
  ring

lemma prob_eq (s : V → ℝ) (ω : Γ → Bool) : prob a b s ω = ∏ g, w a b s g (ω g) := rfl

lemma prob_pos (s : V → ℝ) (ω : Γ → Bool) : 0 < prob a b s ω := prod_pos fun g _ => w_pos a b s g _

/-- Expected value. -/
noncomputable def Ex (s : V → ℝ) (F : (Γ → Bool) → ℝ) : ℝ := ∑ ω, prob a b s ω * F ω

lemma Ex_prod (s : V → ℝ) (f : Γ → Bool → ℝ) : Ex a b s (fun ω => ∏ g, f g (ω g)) = ∏ g, ∑ c, w a b s g c * f g c := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [prob_eq, ← prod_mul_distrib]

lemma Ex_one (s : V → ℝ) : ∑ ω, prob a b s ω = 1 := by
  have := Ex_prod a b s (fun _ _ => 1)
  simp only [prod_const_one, mul_one, w_sum, Ex] at this
  exact this

lemma Ex_mono (s : V → ℝ) {F G : (Γ → Bool) → ℝ} (h : ∀ ω, F ω ≤ G ω) : Ex a b s F ≤ Ex a b s G :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (prob_pos a b s ω).le

lemma Ex_sum (s : V → ℝ) {ι : Type} (S : Finset ι) (F : ι → (Γ → Bool) → ℝ) :
    Ex a b s (fun ω => ∑ i ∈ S, F i ω) = ∑ i ∈ S, Ex a b s (F i) := by
  unfold Ex
  simp only [mul_sum]
  exact sum_comm

lemma Ex_const_mul (s : V → ℝ) (c : ℝ) (F : (Γ → Bool) → ℝ) : Ex a b s (fun ω => c * F ω) = c * Ex a b s F := by
  unfold Ex
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- `E |F| ≤ √(E F²)`. -/
lemma Ex_abs_sq (s : V → ℝ) (F : (Γ → Bool) → ℝ) : Ex a b s (fun ω => |F ω|) ^ 2 ≤ Ex a b s (fun ω => F ω ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Γ → Bool)) (fun ω => Real.sqrt (prob a b s ω))
    (fun ω => Real.sqrt (prob a b s ω) * |F ω|)
  have e1 : ∀ ω, Real.sqrt (prob a b s ω) * (Real.sqrt (prob a b s ω) * |F ω|) = prob a b s ω * |F ω| := fun ω => by
    rw [← mul_assoc, Real.mul_self_sqrt (prob_pos a b s ω).le]
  have e2 : ∀ ω, Real.sqrt (prob a b s ω) ^ 2 = prob a b s ω := fun ω => Real.sq_sqrt (prob_pos a b s ω).le
  simp only [e1, mul_pow, e2, sq_abs, Ex_one, one_mul] at h
  exact h

/-- Markov's inequality. -/
lemma markov (s : V → ℝ) (D : (Γ → Bool) → ℝ) (x y : V) {t : ℝ} :
    t * errorProb a b D x y t s ≤ Ex a b s (fun ω => |D ω - (s x - s y)|) := by
  unfold errorProb Ex
  rw [mul_sum]
  calc _ ≤ ∑ ω with t ≤ |D ω - (s x - s y)|, prob a b s ω * |D ω - (s x - s y)| := by
        refine sum_le_sum fun ω hω => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (mem_filter.1 hω).2 (prob_pos a b s ω).le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => mul_nonneg (prob_pos a b s ω).le (abs_nonneg _)

/-! ### Necessity -/

lemma w_cross {t : ℝ} : 2 * Real.sqrt (win t * win (-t)) ≥ Real.exp (-(t ^ 2 / 8)) := by
  have h1 : win t * win (-t) = (1 / (2 * Real.cosh (t / 2))) ^ 2 := by
    unfold win
    rw [neg_neg, Real.cosh_eq]
    have e1 : Real.exp t = Real.exp (t / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : Real.exp (-t) = Real.exp (-(t / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
    rw [e1, e2]
    have p1 := Real.exp_pos (t / 2)
    have p2 := Real.exp_pos (-(t / 2))
    generalize Real.exp (t / 2) = X at *
    generalize Real.exp (-(t / 2)) = Y at *
    rw [show (2 * ((X + Y) / 2)) = X + Y by ring, one_div_mul_one_div, one_div_pow]
    congr 1
    linear_combination (X * Y - 1) * e3
  have hc := Real.cosh_pos (t / 2)
  rw [h1, Real.sqrt_sq (by positivity)]
  have h2 := Real.cosh_le_exp_half_sq (t / 2)
  have h3 : 2 * (1 / (2 * Real.cosh (t / 2))) = (Real.cosh (t / 2))⁻¹ := by field_simp
  rw [h3, Real.exp_neg]
  refine inv_anti₀ hc (h2.trans (le_of_eq ?_))
  congr 1
  ring

theorem necessary (x y : V) {t : ℝ} (ht : 0 < t) (D : (Γ → Bool) → ℝ)
    (hD : ∀ s : V → ℝ, (∀ v, |s v| ≤ t) → errorProb a b D x y t s ≤ 1 / 4) (B : Set V) (hx : x ∈ B) (hy : y ∉ B) :
    1 / t ^ 2 ≤ (univ.filter fun g => (a g ∈ B ∧ b g ∉ B) ∨ (a g ∉ B ∧ b g ∈ B)).card := by
  let s1 : V → ℝ := fun v => if v ∈ B then t else 0
  let s2 : V → ℝ := fun v => if v ∈ B then -t else 0
  have h1 := hD s1 fun v => by simp only [s1]; split_ifs <;> simp [abs_of_pos ht, ht.le]
  have h2 := hD s2 fun v => by simp only [s2]; split_ifs <;> simp [abs_of_pos ht, ht.le]
  have d1 : s1 x - s1 y = t := by simp [s1, hx, hy]
  have d2 : s2 x - s2 y = -t := by simp [s2, hx, hy]
  unfold errorProb at h1 h2
  rw [d1] at h1
  rw [d2] at h2
  set P := prob a b s1 with hP
  set Q := prob a b s2 with hQ
  have hP0 : ∀ ω, 0 < P ω := prob_pos a b s1
  have hQ0 : ∀ ω, 0 < Q ω := prob_pos a b s2
  -- the overlap is small
  have hmin : ∑ ω, min (P ω) (Q ω) ≤ 1 / 2 := by
    calc ∑ ω, min (P ω) (Q ω) ≤ ∑ ω, ((if t ≤ |D ω - t| then P ω else 0) + (if t ≤ |D ω - -t| then Q ω else 0)) := by
          refine sum_le_sum fun ω _ => ?_
          by_cases c1 : t ≤ |D ω - t|
          · rw [if_pos c1]
            have : 0 ≤ if t ≤ |D ω - -t| then Q ω else 0 := by split_ifs; exacts [(hQ0 ω).le, le_rfl]
            linarith [min_le_left (P ω) (Q ω)]
          · have c2 : t ≤ |D ω - -t| := by
              by_contra c2
              have := (abs_lt.1 (not_le.1 c1)).1
              have := (abs_lt.1 (not_le.1 c2)).2
              linarith
            rw [if_neg c1, if_pos c2, zero_add]
            exact min_le_right _ _
      _ = (∑ ω with t ≤ |D ω - t|, P ω) + ∑ ω with t ≤ |D ω - -t|, Q ω := by rw [sum_add_distrib, sum_filter, sum_filter]
      _ ≤ 1 / 2 := by linarith
  have hsum : ∑ ω, min (P ω) (Q ω) + ∑ ω, max (P ω) (Q ω) = 2 := by
    rw [← sum_add_distrib]
    simp only [min_add_max]
    rw [sum_add_distrib, hP, hQ, Ex_one, Ex_one]
    norm_num
  have haff : (∑ ω, Real.sqrt (P ω * Q ω)) ^ 2 ≤ 3 / 4 := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Γ → Bool)) (fun ω => Real.sqrt (min (P ω) (Q ω)))
      (fun ω => Real.sqrt (max (P ω) (Q ω)))
    have e1 : ∀ ω, Real.sqrt (min (P ω) (Q ω)) * Real.sqrt (max (P ω) (Q ω)) = Real.sqrt (P ω * Q ω) := fun ω => by
      rw [← Real.sqrt_mul (le_min (hP0 ω).le (hQ0 ω).le), min_mul_max]
    have e2 : ∀ ω, Real.sqrt (min (P ω) (Q ω)) ^ 2 = min (P ω) (Q ω) := fun ω => Real.sq_sqrt (le_min (hP0 ω).le (hQ0 ω).le)
    have e3 : ∀ ω, Real.sqrt (max (P ω) (Q ω)) ^ 2 = max (P ω) (Q ω) := fun ω => Real.sq_sqrt (le_max_of_le_left (hP0 ω).le)
    simp only [e1, e2, e3] at h
    have hM : ∑ ω, max (P ω) (Q ω) = 2 - ∑ ω, min (P ω) (Q ω) := by linarith
    rw [hM] at h
    nlinarith
  -- the affinity is a product
  have hprod : ∑ ω, Real.sqrt (P ω * Q ω) = ∏ g, ∑ c, Real.sqrt (w a b s1 g c * w a b s2 g c) := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [hP, hQ, prob_eq, prob_eq, ← prod_mul_distrib, Real.sqrt_prod _ fun g _ => (mul_pos (w_pos a b s1 g _) (w_pos a b s2 g _)).le]
  set S := univ.filter fun g => (a g ∈ B ∧ b g ∉ B) ∨ (a g ∉ B ∧ b g ∈ B) with hS
  have hfac : ∀ g, (if g ∈ S then Real.exp (-(t ^ 2 / 8)) else 1) ≤ ∑ c, Real.sqrt (w a b s1 g c * w a b s2 g c) := by
    intro g
    have hhalf : win 0 * win 0 = (1 / 2) ^ 2 := by unfold win; norm_num
    simp only [Fintype.sum_bool, w, if_true, Bool.false_eq_true, if_false]
    by_cases ha : a g ∈ B <;> by_cases hb : b g ∈ B
    · rw [if_neg (by simp [hS, ha, hb])]
      simp only [s1, s2, ha, hb, if_true, sub_self]
      rw [hhalf, Real.sqrt_sq (by norm_num)]; norm_num
    · rw [if_pos (by simp [hS, ha, hb])]
      simp only [s1, s2, ha, hb, if_true, if_false, sub_zero, zero_sub, neg_neg]
      rw [mul_comm (win (-t)) (win t), ← two_mul]
      exact w_cross
    · rw [if_pos (by simp [hS, ha, hb])]
      simp only [s1, s2, ha, hb, if_true, if_false, sub_zero, zero_sub, neg_neg]
      rw [mul_comm (win (-t)) (win t), ← two_mul]
      exact w_cross
    · rw [if_neg (by simp [hS, ha, hb])]
      simp only [s1, s2, ha, hb, if_false, sub_self]
      rw [hhalf, Real.sqrt_sq (by norm_num)]; norm_num
  have hlow : Real.exp (-(t ^ 2 / 8)) ^ S.card ≤ ∑ ω, Real.sqrt (P ω * Q ω) := by
    rw [hprod]
    refine le_trans (le_of_eq ?_) (prod_le_prod (fun g _ => ?_) fun g _ => hfac g)
    · rw [prod_ite_mem, univ_inter, prod_const]
    · split_ifs <;> positivity
  have h5 : Real.exp (-(S.card * t ^ 2 / 4)) ≤ 3 / 4 := by
    refine le_trans (le_of_eq ?_) ((pow_le_pow_left₀ (by positivity) hlow 2).trans haff)
    rw [← pow_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h6 := Real.add_one_le_exp (-(S.card * t ^ 2 / 4) : ℝ)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### Sufficiency -/

lemma factor_mean (s : V → ℝ) (g : Γ) (z : Bool → ℝ) : ∀ F : Γ → Bool → ℝ, F g = z → (∑ c, w a b s g c * z c = 0) →
    ∏ h, ∑ c, w a b s h c * F h c = 0 := by
  intro F hF hz
  refine prod_eq_zero (mem_univ g) ?_
  rw [hF]
  exact hz

/-- Centered functions of different games are orthogonal. -/
lemma variance (s : V → ℝ) (S : Finset Γ) (z : Γ → Bool → ℝ) (h0 : ∀ g ∈ S, ∑ c, w a b s g c * z g c = 0)
    (h1 : ∀ g ∈ S, ∑ c, w a b s g c * z g c ^ 2 ≤ 1 / 4) :
    Ex a b s (fun ω => (∑ g ∈ S, z g (ω g)) ^ 2) ≤ S.card / 4 := by
  have e1 : ∀ ω : Γ → Bool, (∑ g ∈ S, z g (ω g)) ^ 2 = ∑ g ∈ S, ∑ h ∈ S, z g (ω g) * z h (ω h) := fun ω => by
    rw [sq, sum_mul_sum]
  simp only [e1]
  rw [Ex_sum]
  have e2 : ∀ g ∈ S, Ex a b s (fun ω => ∑ h ∈ S, z g (ω g) * z h (ω h)) ≤ 1 / 4 := by
    intro g hg
    rw [Ex_sum, sum_eq_single_of_mem g hg]
    · have e3 : ∀ ω : Γ → Bool, z g (ω g) * z g (ω g) = ∏ j, (if j = g then fun c => z g c ^ 2 else fun _ => 1) (ω j) := by
        intro ω
        rw [prod_eq_single g]
        · simp [sq]
        · intro j _ hj; simp [hj]
        · simp
      simp only [e3]
      rw [Ex_prod a b s (fun j => if j = g then fun c => z g c ^ 2 else fun _ => 1), prod_eq_single g]
      · simpa using h1 g hg
      · intro j _ hj; simpa [hj] using w_sum a b s j
      · simp
    · intro h hh hne
      have e3 : ∀ ω : Γ → Bool, z g (ω g) * z h (ω h) =
          ∏ j, (if j = g then z g else if j = h then z h else fun _ => 1) (ω j) := by
        intro ω
        rw [← mul_prod_erase univ _ (mem_univ g), prod_eq_single h]
        · simp [hne]
        · intro j hj hj2; simp [(mem_erase.1 hj).1, hj2]
        · intro h2; exact absurd (mem_erase.2 ⟨hne, mem_univ h⟩) h2
      simp only [e3]
      rw [Ex_prod a b s (fun j => if j = g then z g else if j = h then z h else fun _ => 1)]
      exact factor_mean a b s g (z g) _ (by simp) (h0 g hg)
  calc _ ≤ ∑ g ∈ S, (1 / 4 : ℝ) := sum_le_sum e2
    _ = S.card / 4 := by rw [sum_const, nsmul_eq_mul]; ring

end

noncomputable def logit (q : ℝ) : ℝ := Real.log q - Real.log (1 - q)

lemma logit_win (d : ℝ) : logit (win d) = d := by
  have h : 1 - win d = win d * Real.exp (-d) := by
    unfold win
    have := Real.exp_pos (-d)
    field_simp
    ring
  unfold logit
  rw [h, Real.log_mul (win_pos d).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

lemma logit_lip_aux {c p q : ℝ} (hc : 0 < c) (hp : c ≤ p) (hp' : c ≤ 1 - p) (hq : c ≤ q) (hq' : c ≤ 1 - q) :
    logit q - logit p ≤ 2 / c * |q - p| := by
  have aux : ∀ {u v : ℝ}, c ≤ u → c ≤ v → Real.log u - Real.log v ≤ |u - v| / c := by
    intro u v hu hv
    have hu0 := hc.trans_le hu
    have hv0 := hc.trans_le hv
    rw [← Real.log_div hu0.ne' hv0.ne']
    calc Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu0 hv0)
      _ = (u - v) / v := by field_simp
      _ ≤ |u - v| / v := div_le_div_of_nonneg_right (le_abs_self _) hv0.le
      _ ≤ |u - v| / c := div_le_div_of_nonneg_left (abs_nonneg _) hc hv
  have h1 := aux hq hp
  have h2 := aux hp' hq'
  rw [show 1 - p - (1 - q) = q - p by ring] at h2
  unfold logit
  have : 2 / c * |q - p| = |q - p| / c + |q - p| / c := by ring
  linarith

noncomputable def clip (R q : ℝ) : ℝ := max (win (-R)) (min (win R) q)

lemma logit_clip {R d q : ℝ} (hR : 0 ≤ R) (hd : |d| ≤ R) : |logit (clip R q) - d| ≤ 4 * Real.exp R * |q - win d| := by
  have hd1 := abs_le.1 hd
  have p1 : win (-R) ≤ win d := win_mono hd1.1
  have p2 : win d ≤ win R := win_mono hd1.2
  have p3 : win (-R) ≤ win R := win_mono (by linarith)
  have c1 : win (-R) ≤ clip R q := le_max_left _ _
  have c2 : clip R q ≤ win R := max_le p3 (min_le_left _ _)
  have e := win_neg R
  have hcl : |clip R q - win d| ≤ |q - win d| := by
    unfold clip
    rcases le_total (win R) q with h | h
    · rw [min_eq_left h, max_eq_right p3, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right h]
      rcases le_total (win (-R)) q with h' | h'
      · rw [max_eq_right h']
      · rw [max_eq_left h', abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have h2c : 2 / win (-R) ≤ 4 * Real.exp R := by
    unfold win
    rw [neg_neg]
    have := Real.one_le_exp hR
    rw [div_div_eq_mul_div, div_one]
    linarith
  have hw := win_pos (-R)
  have key : |logit (clip R q) - logit (win d)| ≤ 2 / win (-R) * |clip R q - win d| := by
    refine abs_sub_le_iff.2 ⟨logit_lip_aux hw p1 (by linarith) c1 (by linarith), ?_⟩
    rw [abs_sub_comm]
    exact logit_lip_aux hw c1 (by linarith) p1 (by linarith)
  rw [logit_win] at key
  exact key.trans (mul_le_mul h2c hcl (abs_nonneg _) (by positivity))

section
variable {V Γ : Type} [Fintype Γ] (a b : Γ → V)

/-- The frequency of wins of `u` in the games of `S`, all of which are played by `u` and one opponent. -/
noncomputable def freq (S : Finset Γ) (u : V) (ω : Γ → Bool) : ℝ :=
  (∑ g ∈ S, if a g = u then (if ω g then (1 : ℝ) else 0) else (if ω g then 0 else 1)) / S.card

lemma freq_err (s : V → ℝ) (S : Finset Γ) (u u' : V) (hS : ∀ g ∈ S, (a g = u ∧ b g = u') ∨ (a g = u' ∧ b g = u)) {m : ℕ} (hm : 0 < m)
    (hmS : m ≤ S.card) : Ex a b s (fun ω => |freq a S u ω - win (s u - s u')|) ≤ 1 / (2 * Real.sqrt m) := by
  set p := win (s u - s u') with hp
  have hq : win (s u' - s u) = 1 - p := by rw [show s u' - s u = -(s u - s u') by ring, win_neg]
  let z : Γ → Bool → ℝ := fun g c => (if a g = u then (if c then (1 : ℝ) else 0) else (if c then 0 else 1)) - p
  have hw : ∀ g ∈ S, ∑ c, w a b s g c * z g c = 0 ∧ ∑ c, w a b s g c * z g c ^ 2 = p * (1 - p) := by
    intro g hg
    simp only [Fintype.sum_bool, w, z, if_true, Bool.false_eq_true, if_false]
    by_cases ha : a g = u
    · have hb : b g = u' := by
        rcases hS g hg with h | h
        · exact h.2
        · rw [h.2, ← ha, h.1]
      simp only [ha, hb, if_true, ← hp, hq]
      constructor <;> ring
    · have h : a g = u' ∧ b g = u := by
        rcases hS g hg with h | h
        · exact absurd h.1 ha
        · exact h
      have hne : ¬ u' = u := fun h' => ha (h.1.trans h')
      simp only [h.1, h.2, hne, if_false, ← hp, hq]
      constructor <;> ring
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hm.trans_le hmS
  have hv := variance a b s S z (fun g hg => (hw g hg).1) (fun g hg => by
    rw [(hw g hg).2]; nlinarith [sq_nonneg (p - 1 / 2)])
  have e : ∀ ω, freq a S u ω - p = (∑ g ∈ S, z g (ω g)) / S.card := by
    intro ω
    simp only [z, freq, sum_sub_distrib, sum_const, nsmul_eq_mul]
    field_simp
  have h1 := Ex_abs_sq a b s (fun ω => freq a S u ω - p)
  have h2 : Ex a b s (fun ω => (freq a S u ω - p) ^ 2) ≤ 1 / (4 * m) := by
    have e2 : ∀ ω, (freq a S u ω - p) ^ 2 = (1 / (S.card : ℝ) ^ 2) * (∑ g ∈ S, z g (ω g)) ^ 2 := fun ω => by rw [e, div_pow]; ring
    simp only [e2]
    rw [Ex_const_mul]
    calc _ ≤ 1 / (S.card : ℝ) ^ 2 * (S.card / 4) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = 1 / (4 * S.card) := by field_simp
      _ ≤ 1 / (4 * m) := by
        have : (0 : ℝ) < m := by exact_mod_cast hm
        exact one_div_le_one_div_of_le (by positivity) (by have : (m : ℝ) ≤ S.card := by exact_mod_cast hmS
                                                           linarith)
  refine (sq_le_sq₀ (sum_nonneg fun ω _ => mul_nonneg (prob_pos a b s ω).le (abs_nonneg _)) (by positivity)).1 ?_
  refine (h1.trans h2).trans (le_of_eq ?_)
  rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  norm_num

theorem sufficient (x y : V) {t : ℝ} (ht : 0 < t) (R : ℝ) (k m : ℕ) (v : ℕ → V) (hR : 0 ≤ R) (hk : 1 ≤ k) (hx : v 0 = x) (hy : v k = y)
    (hm : 64 * (k : ℝ) ^ 2 * Real.exp (2 * R) / t ^ 2 ≤ m)
    (hS : ∀ i < k, m ≤ (univ.filter fun g => (a g = v i ∧ b g = v (i + 1)) ∨ (a g = v (i + 1) ∧ b g = v i)).card) :
    ∃ D : (Γ → Bool) → ℝ, ∀ s : V → ℝ, (∀ i < k, |s (v i) - s (v (i + 1))| ≤ R) → errorProb a b D x y t s ≤ 1 / 4 := by
  let S : ℕ → Finset Γ := fun i => univ.filter fun g => (a g = v i ∧ b g = v (i + 1)) ∨ (a g = v (i + 1) ∧ b g = v i)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hmr : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hm0 : 0 < m := by exact_mod_cast hmr
  refine ⟨fun ω => ∑ i ∈ range k, logit (clip R (freq a (S i) (v i) ω)), fun s hs => ?_⟩
  have htel : s x - s y = ∑ i ∈ range k, (s (v i) - s (v (i + 1))) := by
    rw [sum_range_sub' (fun i => s (v i)) k, hx, hy]
  have h1 := markov a b s (fun ω => ∑ i ∈ range k, logit (clip R (freq a (S i) (v i) ω))) x y (t := t)
  have h2 : Ex a b s (fun ω => |∑ i ∈ range k, logit (clip R (freq a (S i) (v i) ω)) - (s x - s y)|) ≤
      k * (4 * Real.exp R * (1 / (2 * Real.sqrt m))) := by
    calc _ ≤ Ex a b s (fun ω => ∑ i ∈ range k, 4 * Real.exp R * |freq a (S i) (v i) ω - win (s (v i) - s (v (i + 1)))|) := by
          refine Ex_mono a b s fun ω => ?_
          rw [htel, ← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
          exact logit_clip hR (hs i (mem_range.1 hi))
      _ = ∑ i ∈ range k, 4 * Real.exp R * Ex a b s (fun ω => |freq a (S i) (v i) ω - win (s (v i) - s (v (i + 1)))|) := by
          rw [Ex_sum]
          exact sum_congr rfl fun i _ => Ex_const_mul a b s _ _
      _ ≤ ∑ i ∈ range k, 4 * Real.exp R * (1 / (2 * Real.sqrt m)) := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact freq_err a b s (S i) (v i) (v (i + 1)) (fun g hg => (mem_filter.1 hg).2) hm0 (hS i (mem_range.1 hi))
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have h3 : 8 * k * Real.exp R / t ≤ Real.sqrt m := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hm)
    rw [show 2 * R = R + R by ring, Real.exp_add]
    ring
  have hsq : 0 < Real.sqrt m := Real.sqrt_pos.2 hmr
  have h4 : k * (4 * Real.exp R * (1 / (2 * Real.sqrt m))) ≤ t * (1 / 4) := by
    rw [div_le_iff₀ ht] at h3
    have : k * (4 * Real.exp R * (1 / (2 * Real.sqrt m))) = (2 * k * Real.exp R) / Real.sqrt m := by field_simp; ring
    rw [this, div_le_iff₀ hsq]
    linarith
  exact le_of_mul_le_mul_left (h1.trans (h2.trans h4)) ht

end

end OMA.MO25759

open OMA.MO25759 in
theorem OMA.solution : type_of% @OMA.S_mo_25759_c2.main := by
  intro V Γ _ a b x y t ht
  exact ⟨fun D hD B hx hy => necessary a b x y ht D hD B hx hy,
    fun R k m v hR hk hx hy hm hS => sufficient a b x y ht R k m v hR hk hx hy hm hS⟩
