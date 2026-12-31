import OMAStatements.S_mo_25759_c2

-- Credit: @al5ar8
-- MathOverflow 25759, corrected finite logistic comparison model.
-- https://mathoverflow.net/questions/25759

open OMA.S_mo_25759_c2 Finset
namespace Ratings
noncomputable section
open scoped Classical
variable {V Γ : Type} [Fintype Γ]

lemma wp (d : ℝ) : 0 < win d := by unfold win; positivity

lemma wc (d : ℝ) : win d + win (-d) = 1 := by
  unfold win
  rw [neg_neg, Real.exp_neg]
  have := Real.exp_pos d
  field_simp
  ring

def wt (d : ℝ) (z : Bool) := if z then win d else win (-d)

lemma wtpos (d : ℝ) (z : Bool) : 0 ≤ wt d z := by
  unfold wt
  split <;> exact (wp _).le

lemma wtSum (d : ℝ) : ∑ z, wt d z = 1 := by
  simp [wt, wc]

variable (a b : Γ → V)

def gap (s : V → ℝ) (g : Γ) := s (a g) - s (b g)

lemma probEq (s : V → ℝ) (w : Γ → Bool) :
    prob a b s w = ∏ g, wt (gap a b s g) (w g) := by
  simp [prob, wt, gap]

lemma mass (s : V → ℝ) : ∑ w, prob a b s w = 1 := by
  simp_rw [probEq]
  rw [← Fintype.prod_sum (fun g z => wt (gap a b s g) z)]
  simp only [wtSum, prod_const_one]

lemma pn (s : V → ℝ) (w : Γ → Bool) : 0 ≤ prob a b s w := by
  rw [probEq]
  exact prod_nonneg fun _ _ => wtpos _ _

/-- The affinity of opposite Bernoulli logits is the reciprocal of cosh(d/2). -/
lemma oneAffinity (d : ℝ) :
    Real.exp (-(d^2 / 8)) ≤ ∑ z, Real.sqrt (wt d z * wt (-d) z) := by
  simp only [Fintype.sum_bool, wt, Bool.false_eq_true, if_false, if_true, neg_neg]
  rw [mul_comm (win (-d)), ← two_mul]
  have h : 0 < Real.cosh (d/2) := Real.cosh_pos _
  have eq : 2 * Real.sqrt (win d * win (-d)) = (Real.cosh (d/2))⁻¹ := by
    have hp := wp d
    have hq := wp (-d)
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), inv_pow]
    have e : Real.cosh (d / 2) ^ 2 = (1 + Real.exp (-d)) * (1 + Real.exp d) / 4 := by
      have ht := Real.cosh_two_mul (d / 2)
      rw [show 2 * (d / 2) = d by ring, Real.sinh_sq, Real.cosh_eq] at ht
      have he : Real.exp (-d) * Real.exp d = 1 := by rw [← Real.exp_add]; simp
      linarith
    rw [e, win, win, neg_neg, inv_div, div_eq_mul_inv (4 : ℝ), mul_inv]
    ring
  rw [eq, Real.exp_neg]
  apply (inv_le_inv₀ (by positivity) h).mpr
  rw [show d ^ 2 / 8 = (d / 2)^2 / 2 by ring]
  exact Real.cosh_le_exp_half_sq _

lemma affinity (s : V → ℝ) :
    Real.exp (∑ g, -((gap a b s g)^2 / 8)) ≤
      ∑ w, Real.sqrt (prob a b s w * prob a b (fun i => -s i) w) := by
  have hn (g : Γ) : gap a b (fun i => -s i) g = -gap a b s g := by unfold gap; ring
  rw [Real.exp_sum]
  refine le_trans (prod_le_prod (fun _ _ => (Real.exp_pos _).le)
    (fun g _ => oneAffinity (gap a b s g))) ?_
  rw [Fintype.prod_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro w _
  simp_rw [probEq, hn]
  rw [← prod_mul_distrib, Real.sqrt_prod _ (fun i _ => mul_nonneg (wtpos _ _) (wtpos _ _))]

/-- At least one of the two estimates misses its target by at least t.
Weight the missed profile more heavily in the arithmetic-geometric mean bound. -/
lemma testBound (p q z t : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Real.sqrt (p*q) ≤ p/4 + q/4 + (3/4)*(if t ≤ |z-t| then p else 0)
      + (3/4)*(if t ≤ |z- -t| then q else 0) := by
  have hs := Real.sq_sqrt (mul_nonneg hp hq)
  have h₁ : Real.sqrt (p*q) ≤ p + q/4 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (p-q/4)]
  have h₂ : Real.sqrt (p*q) ≤ p/4 + q := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (p/4-q)]
  split_ifs <;> linarith [le_abs_self (z- -t), neg_le_abs (z-t)]

/-- Opposite ratings on B and zero outside B affect only the crossing games. -/
lemma cut (x y : V) (t : ℝ) (ht : 0 < t) (D : (Γ → Bool) → ℝ)
    (hD : ∀ s : V → ℝ, (∀ v, |s v| ≤ t) → errorProb a b D x y t s ≤ 1 / 4)
    (B : Set V) (hx : x ∈ B) (hy : y ∉ B) :
    1 / t ^ 2 ≤ (univ.filter fun g => (a g ∈ B ∧ b g ∉ B) ∨ (a g ∉ B ∧ b g ∈ B)).card := by
  let s : V → ℝ := fun v => if v ∈ B then t else 0
  have hs (v : V) : |s v| ≤ t := by unfold s; split <;> simp [abs_of_pos ht, ht.le]
  have he := hD s hs
  have hf := hD (fun v => -s v) (fun v => by simpa using hs v)
  unfold errorProb at he hf
  have e : s x = t := if_pos hx
  have f : s y = 0 := if_neg hy
  rw [e, f, sub_zero, sum_filter] at he
  simp only [e, f, neg_zero, sub_zero, sum_filter] at hf
  have h := le_trans (Real.add_one_le_exp _) ((affinity a b s).trans
    (sum_le_sum (fun w _ => testBound _ _ (D w) t (pn a b s w) (pn a b (fun i => -s i) w))))
  simp only [sum_add_distrib, div_eq_mul_inv _ (4 : ℝ), ← sum_mul, ← mul_sum, mass] at h
  let C (g : Γ) := (a g ∈ B ∧ b g ∉ B) ∨ (a g ∉ B ∧ b g ∈ B)
  have hg (g : Γ) : -((gap a b s g)^2 / 8) = if C g then -(t^2/8) else 0 := by
    by_cases ha : a g ∈ B <;> by_cases hb : b g ∈ B <;> simp [C, gap, s, ha, hb]
  simp_rw [hg] at h
  rw [← sum_filter, sum_const, nsmul_eq_mul] at h
  change 1 / t ^ 2 ≤ ((univ.filter C).card : ℝ)
  apply (div_le_iff₀ (by positivity : 0 < t ^ 2)).mpr
  linarith

/-- Factoring the finite product kills a cross term on distinct games. -/
lemma orth (s : V → ℝ) (g h : Γ) (hne : g ≠ h) (F G : Bool → ℝ)
    (hf : ∑ z, wt (gap a b s g) z * F z = 0) :
    ∑ w, prob a b s w * (F (w g) * G (w h)) = 0 := by
  let f (i : Γ) (z : Bool) := wt (gap a b s i) z *
    ((if g = i then F z else 1) * (if h = i then G z else 1))
  have he (w : Γ → Bool) : prob a b s w * (F (w g) * G (w h)) = ∏ i, f i (w i) := by
    simp only [probEq, f, prod_mul_distrib, Fintype.prod_ite_eq]
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  apply prod_eq_zero (mem_univ g)
  simpa [f, hne.symm] using hf

lemma moment (s : V → ℝ) (I : Finset Γ) (F : Γ → Bool → ℝ)
    (hf : ∀ g ∈ I, ∑ z, wt (gap a b s g) z * F g z = 0)
    (hb : ∀ g ∈ I, ∀ z, F g z ^ 2 ≤ 1) :
    ∑ w, prob a b s w * (∑ g ∈ I, F g (w g))^2 ≤ (I.card : ℝ) := by
  have expand (w : Γ → Bool) :
      prob a b s w * (∑ g ∈ I, F g (w g))^2 =
        ∑ g ∈ I, ∑ h ∈ I, prob a b s w * (F g (w g) * F h (w h)) := by
    rw [sq, sum_mul_sum]
    simp only [mul_sum]
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ ≤ ∑ _g ∈ I, (1 : ℝ) := by
      apply sum_le_sum
      intro g hg
      rw [sum_comm, sum_eq_single_of_mem g hg]
      · rw [← mass a b s]
        apply sum_le_sum
        intro w _
        rw [← sq]
        exact mul_le_of_le_one_right (pn a b s w) (hb g hg _)
      · intro h _ hne
        exact orth a b s g h hne.symm _ _ (hf g hg)
    _ = _ := by simp

def clip (x : ℝ) := Real.log (max 1 x)

lemma clip_one (x y : ℝ) : clip x - clip y ≤ |x-y| := by
  have hx : 0 < max 1 x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hy : 0 < max 1 y := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  unfold clip
  rw [← Real.log_div hx.ne' hy.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hy]
  have hm := le_max_left (1 : ℝ) y
  have h := mul_le_mul_of_nonneg_left hm (abs_nonneg (x-y))
  apply max_le <;> linarith [le_max_right (1 : ℝ) y, le_abs_self (x-y), abs_nonneg (x-y)]

lemma clip_lip (x y : ℝ) : |clip x - clip y| ≤ |x-y| := by
  have h := clip_one y x
  rw [abs_sub_comm] at h
  exact abs_le.mpr ⟨by linarith, clip_one _ _⟩

/-- Floor both empirical probabilities at 1 / (2 exp R) before taking log odds.
The common scale disappears in the difference of logarithms. -/
def est (R u : ℝ) := clip (2 * Real.exp R * u) - clip (2 * Real.exp R * (1-u))

lemma est_exact (R d : ℝ) (hd : |d| ≤ R) : est R (win d) = d := by
  have hr : 1 ≤ Real.exp R := Real.one_le_exp_iff.mpr ((abs_nonneg d).trans hd)
  have aux (z : ℝ) (hz : |z| ≤ R) : 1 ≤ 2 * Real.exp R * win z := by
    unfold win
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [Real.exp_le_exp.mpr ((neg_le_abs z).trans hz)]
  have hc : 1 - win d = win (-d) := by linarith [wc d]
  unfold est clip
  rw [hc, max_eq_right (aux d hd), max_eq_right (aux (-d) (by simpa using hd))]
  have he : win d = Real.exp d * win (-d) := by
    unfold win
    rw [neg_neg, Real.exp_neg]
    have := Real.exp_pos d
    field_simp
    ring
  have hp := wp (-d)
  rw [he, mul_left_comm (2 * Real.exp R), Real.log_mul (Real.exp_pos d).ne' (by positivity),
    Real.log_exp]
  ring

lemma est_lip (R d u : ℝ) (hd : |d| ≤ R) :
    (est R u - d)^2 ≤ 16 * Real.exp (2*R) * (u-win d)^2 := by
  let A := 2 * Real.exp R
  have ha : 0 < A := by unfold A; positivity
  have h₁ := clip_lip (A*u) (A*win d)
  have h₂ := clip_lip (A*(1-u)) (A*(1-win d))
  rw [← mul_sub, abs_mul, abs_of_pos ha] at h₁
  rw [← mul_sub, show 1-u-(1-win d) = -(u-win d) by ring, abs_mul,
    abs_of_pos ha, abs_neg] at h₂
  have h : |est R u - d| ≤ 2 * A * |u-win d| := by
    conv_lhs => rw [← est_exact R d hd]
    change |(clip (A*u) - clip (A*(1-u))) - (clip (A*win d) - clip (A*(1-win d)))| ≤ _
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, sq_abs] at hs
  unfold A at hs
  rw [show 2*R = R+R by ring, Real.exp_add]
  linarith

def avg (I : Finset Γ) (f : Γ → Bool → ℝ) (w : Γ → Bool) : ℝ :=
  (∑ g ∈ I, f g (w g)) / I.card

lemma avg_moment (s : V → ℝ) (I : Finset Γ) (f : Γ → Bool → ℝ) (p : ℝ)
    (hi : 0 < (I.card : ℝ))
    (hf : ∀ g ∈ I, ∑ z, wt (gap a b s g) z * (f g z - p) = 0)
    (hb : ∀ g ∈ I, ∀ z, (f g z - p)^2 ≤ 1) :
    ∑ w, prob a b s w * (avg I f w - p)^2 ≤ 1 / (I.card : ℝ) := by
  have hm := moment a b s I (fun g z => f g z - p) hf hb
  have h (w : Γ → Bool) :
      prob a b s w * (avg I f w - p)^2 =
      prob a b s w * (∑ g ∈ I, (f g (w g) - p))^2 * ((I.card : ℝ)^2)⁻¹ := by
    rw [avg, sum_sub_distrib, sum_const, nsmul_eq_mul]
    field_simp

  simp_rw [h]
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ ((I.card : ℝ)^2)⁻¹)).trans ?_
  exact le_of_eq (by field_simp)

def games (x y : V) := univ.filter fun g => (a g = x ∧ b g = y) ∨ (a g = y ∧ b g = x)

def score (x : V) (g : Γ) (z : Bool) : ℝ :=
  if a g = x then (if z then 1 else 0) else (if z then 0 else 1)

lemma score_center (s : V → ℝ) (x y : V) (g : Γ) (hg : g ∈ games a b x y) :
    ∑ z, wt (gap a b s g) z * (score a x g z - win (s x - s y)) = 0 := by
  have hc := wc (s x - s y)
  obtain h | h := (mem_filter.mp hg).2
  · simp only [Fintype.sum_bool, wt, gap, score, h.1, h.2, if_true, Bool.false_eq_true, if_false]
    nlinarith [congrArg (fun u => u * win (s x - s y)) hc]
  · by_cases e : y = x
    · subst y
      simp [wt, gap, score, h.1, h.2, win]
      norm_num
    · rw [Fintype.sum_bool]
      simp only [wt, gap, score, h.1, h.2, if_neg e, if_true, Bool.false_eq_true,
        if_false, show s y - s x = -(s x - s y) by ring, neg_neg]
      nlinarith [congrArg (fun u => u * win (s x - s y)) hc]

omit [Fintype Γ] in
lemma score_bdd (x : V) (g : Γ) (z : Bool) (d : ℝ) :
    (score a x g z - win d)^2 ≤ 1 := by
  have hp := wp d
  have hu : win d ≤ 1 := by linarith [wc d, wp (-d)]
  have h : |score a x g z - win d| ≤ 1 := by
    rw [abs_le]
    unfold score
    split_ifs <;> constructor <;> linarith
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2

def link (R : ℝ) (x y : V) (w : Γ → Bool) : ℝ :=
  est R (avg (games a b x y) (score a x) w)

lemma link_bound (R : ℝ) (x y : V) (m : ℕ) (hm : 0 < (m : ℝ))
    (hI : m ≤ (games a b x y).card) (s : V → ℝ) (hs : |s x - s y| ≤ R) :
    ∑ w, prob a b s w * (link a b R x y w - (s x - s y))^2 ≤
      16 * Real.exp (2*R) * (1 / (m : ℝ)) := by
  let I := games a b x y
  have hi : (m : ℝ) ≤ I.card := by exact_mod_cast hI
  have hv := avg_moment a b s I (score a x) (win (s x - s y)) (hm.trans_le hi)
    (score_center a b s x y) (fun g _ z => score_bdd a x g z _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv.trans (one_div_le_one_div_of_le hm hi))
    (by positivity : 0 ≤ 16 * Real.exp (2*R)))
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  rw [mul_left_comm (16 * Real.exp (2*R))]
  exact mul_le_mul_of_nonneg_left (est_lip R _ _ hs) (pn a b s w)

lemma markov (s : V → ℝ) (D : (Γ → Bool) → ℝ) (x y : V) (t : ℝ) (ht : 0 < t)
    (h : ∑ w, prob a b s w * (D w - (s x - s y))^2 ≤ t^2/4) :
    errorProb a b D x y t s ≤ 1 / 4 := by
  have hle : errorProb a b D x y t s * t^2 ≤ t^2 / 4 := by
    unfold errorProb
    rw [sum_filter, sum_mul]
    apply le_trans _ h
    apply sum_le_sum
    intro w _
    split
    · next hw =>
        have hsq := pow_le_pow_left₀ ht.le hw 2
        rw [sq_abs] at hsq
        exact mul_le_mul_of_nonneg_left hsq (pn a b s w)
    · rw [zero_mul]
      exact mul_nonneg (pn a b s w) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < t ^ 2)
  linarith

/-- Sum the estimated differences. Cauchy-Schwarz permits repeated links,
so we do not need independent errors on different links of the chain. -/
lemma path (x y : V) (t : ℝ) (ht : 0 < t) (R : ℝ) (k m : ℕ) (v : ℕ → V)
    (_hR : 0 ≤ R) (hk : 1 ≤ k) (hx : v 0 = x) (hy : v k = y)
    (hm : 64 * (k : ℝ)^2 * Real.exp (2*R) / t^2 ≤ m)
    (hi : ∀ i < k, m ≤ (games a b (v i) (v (i+1))).card) :
    ∃ D : (Γ → Bool) → ℝ, ∀ s : V → ℝ, (∀ i < k, |s (v i) - s (v (i+1))| ≤ R) →
      errorProb a b D x y t s ≤ 1/4 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  have hm' : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm
  let L (i : ℕ) := link a b R (v i) (v (i+1))
  let D (w : Γ → Bool) := ∑ i ∈ range k, L i w
  refine ⟨D, ?_⟩
  intro s hs
  let E (i : ℕ) (w : Γ → Bool) := L i w - (s (v i) - s (v (i+1)))
  have he (w : Γ → Bool) : D w - (s x - s y) = ∑ i ∈ range k, E i w := by
    unfold E D
    rw [sum_sub_distrib, sum_range_sub' (fun i => s (v i)), hx, hy]
  apply markov a b s D x y t ht
  calc
    _ ≤ (k : ℝ) * ∑ w, ∑ i ∈ range k, prob a b s w * E i w ^ 2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro w _
      rw [he, ← mul_sum, mul_left_comm (k : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (pn a b s w)
      simpa using sum_mul_sq_le_sq_mul_sq (range k) (fun _ => (1 : ℝ)) (fun i => E i w)
    _ ≤ (k : ℝ) * ∑ _i ∈ range k, 16 * Real.exp (2*R) * (1 / (m : ℝ)) := by
      rw [sum_comm]
      apply mul_le_mul_of_nonneg_left _ hk'.le
      apply sum_le_sum
      intro i hi'
      have hi'' := mem_range.mp hi'
      exact link_bound a b R _ _ m hm' (hi i hi'') s (hs i hi'')
    _ ≤ t^2 / 4 := by
      rw [sum_const, card_range, nsmul_eq_mul]
      have bound := (div_le_iff₀ (by positivity : 0 < t^2)).mp hm
      field_simp
      linarith

end
end Ratings

theorem OMA.solution : type_of% @OMA.S_mo_25759_c2.main := by
  intro V Γ inst a b x y t ht
  exact ⟨Ratings.cut a b x y t ht, Ratings.path a b x y t ht⟩
