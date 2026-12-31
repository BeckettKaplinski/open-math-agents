import OMAStatements.S_oeis_a381169

-- Reduction oeis-a381169.R1 of A381169: List of twin prime averages (A014574) is partitioned by including as many elements as possible in the n-th partition, Ln, such tha
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a381169_R1

open OMA.S_oeis_a381169
open Filter Topology Finset
open scoped Classical

/- At fixed window sizes, condition on the order of past gaps and on
   comparisons of their values with the future maximum. The first
   future gap should realize this maximum a fraction 1/(r+1) of the
   time, with or without ties. No conditional division is used. -/
def H1 : Prop :=
  let g := gap twinMidpoint
  let av := fun (u : ℕ → Prop) (n : ℕ) =>
    (∑ i ∈ range n, if u i then (1:ℝ) else 0) / n
  ∀ (h r : ℕ) (U : ℕ → Prop),
      (∀ i j : ℕ, h ≤ i → h ≤ j →
        (∀ a b : ℕ, a ≤ h → b ≤ h → (g (i-a) ≤ g (i-b) ↔ g (j-a) ≤ g (j-b))) →
        (∀ a : ℕ, a ≤ h → ∀ R : ℕ → ℕ → Prop, R = (· < ·) ∨ R = (· ≤ ·) →
          ((∀ k, i < k → k ≤ i+r+1 → R (g k) (g (i-a))) ↔
           (∀ k, j < k → k ≤ j+r+1 → R (g k) (g (j-a))))) →
        (U i ↔ U j)) →
      ∀ R : ℕ → ℕ → Prop, R = (· < ·) ∨ R = (· ≤ ·) →
      Tendsto (fun n => (r+1:ℝ) * av (fun i => U i ∧
        ∀ k, i+1 < k → k ≤ i+r+1 → R (g k) (g (i+1))) n - av U n) atTop (𝓝 0)

def H2 : Prop :=
  let g := gap primeAt
  let av := fun (u : ℕ → Prop) (n : ℕ) =>
    (∑ i ∈ range n, if u i then (1:ℝ) else 0) / n
  ∀ (h r : ℕ) (U : ℕ → Prop),
      (∀ i j : ℕ, h ≤ i → h ≤ j →
        (∀ a b : ℕ, a ≤ h → b ≤ h → (g (i-a) ≤ g (i-b) ↔ g (j-a) ≤ g (j-b))) →
        (∀ a : ℕ, a ≤ h → ∀ R : ℕ → ℕ → Prop, R = (· < ·) ∨ R = (· ≤ ·) →
          ((∀ k, i < k → k ≤ i+r+1 → R (g k) (g (i-a))) ↔
           (∀ k, j < k → k ≤ j+r+1 → R (g k) (g (j-a))))) →
        (U i ↔ U j)) →
      ∀ R : ℕ → ℕ → Prop, R = (· < ·) ∨ R = (· ≤ ·) →
      Tendsto (fun n => (r+1:ℝ) * av (fun i => U i ∧
        ∀ k, i+1 < k → k ≤ i+r+1 → R (g k) (g (i+1))) n - av U n) atTop (𝓝 0)

/- A descending pair covering the current position should rarely
   start far in the past. The estimate concerns raw gaps only. -/
def H3 : Prop :=
  let g := gap twinMidpoint
  let av := fun (u : ℕ → Prop) (n : ℕ) =>
    (∑ i ∈ range n, if u i then (1:ℝ) else 0) / n
  ∀ ε : ℝ, 0 < ε → ∃ h : ℕ, ∀ᶠ n in atTop,
      av (fun i => ∃ p, p+h < i ∧ g (p+1) < g p ∧
        ∀ j, p+1 < j → j ≤ i → g j ≤ g (p+1)) n ≤ ε

def H4 : Prop :=
  let g := gap primeAt
  let av := fun (u : ℕ → Prop) (n : ℕ) =>
    (∑ i ∈ range n, if u i then (1:ℝ) else 0) / n
  ∀ ε : ℝ, 0 < ε → ∃ h : ℕ, ∀ᶠ n in atTop,
      av (fun i => ∃ p, p+h < i ∧ g (p+1) < g p ∧
        ∀ j, p+1 < j → j ≤ i → g j ≤ g (p+1)) n ≤ ε

/- Write p r for the density of cuts higher than each of the next r
   gaps, and q r for that of positions covered through r further
   gaps by a pair starting earlier. We first work with limits along
   an arbitrary convergent subsequence. The two peak counts imply
   that q (r+1) - p r is constant. The long-span estimate eliminates
   this constant, leaving a single recurrence. -/
lemma force_law (p q : ℕ → ℝ)
    (hp : ∀ r, 0 ≤ p r) (hq : ∀ r, 0 ≤ q r)
    (first : ∀ r : ℕ, (r + 1 : ℝ) * p r + p (r+1) + q (r+1) = 1)
    (second : ∀ r : ℕ, (r + 1 : ℝ) * (q r - q (r+1)) = p (r+1))
    (small : ∀ ε : ℝ, 0 < ε → ∃ r, q r ≤ ε) :
    (∀ r : ℕ, (r + 2 : ℝ) * p r + p (r+1) = 1) ∧
    (∀ r, q (r+1) = p r) := by
  have aux (r : ℕ) : (r + 2 : ℝ) * p r + q (r+2) = 1 := by
    have a := first (r+1)
    have b := second (r+1)
    push_cast at a b
    apply mul_left_cancel₀ (show (r : ℝ) + 1 ≠ 0 by positivity)
    linear_combination ((r:ℝ)+2) * first r - a - b
  have diff (r : ℕ) : q (r+1) - p r = q 1 - p 0 := by
    induction r with
    | zero => rfl
    | succ r ih => linarith only [aux r, first r, ih]
  have qm : Antitone q := by
    apply antitone_nat_of_succ_le
    intro r
    by_contra! hn
    have hh := mul_neg_of_pos_of_neg (show (0:ℝ) < r + 1 by positivity)
      (sub_neg.mpr hn)
    linarith only [hh, second r, hp (r+1)]
  have hd : q 1 - p 0 = 0 := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨r, hr⟩ := small _ (half_pos h)
      linarith only [h, hr, diff r, hp r, qm (Nat.le_succ r)]
    · by_contra! h
      obtain ⟨r, hr⟩ := exists_nat_gt (1 / (p 0 - q 1))
      have hb := (div_lt_iff₀ (by linarith : 0 < p 0 - q 1)).mp hr
      have hl : p 0 - q 1 ≤ p r := by linarith only [diff r, hq (r+1)]
      linarith only [hb, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg r),
        first r, hp (r+1), hq (r+1), hp r]
  constructor
  · intro r
    linarith only [first r, diff r, hd]
  · intro r
    linarith only [diff r, hd]

/- The alternating exponential series telescopes against the
   recurrence. The cut density is exp (-1). -/
lemma moment_zero (p : ℕ → ℝ) (hp : ∀ r, 0 ≤ p r)
    (law : ∀ r : ℕ, (r + 2 : ℝ) * p r + p (r+1) = 1) :
    p 0 = Real.exp (-1) := by
  let a := fun i : ℕ => (-1:ℝ)^i / i.factorial
  have ha : HasSum a (Real.exp (-1)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have s (n : ℕ) : (∑ j ∈ range (n+2), a j) = p 0 + a (n+1) * p n := by
    induction n with
    | zero => norm_num [a, sum_range_succ]
    | succ n ih =>
      rw [show n.succ + 2 = n + 2 + 1 by omega, sum_range_succ, ih]
      have ht : a (n+1) = -((n:ℝ)+2) * a (n+2) := by
        unfold a
        rw [pow_succ _ (n+1), Nat.factorial_succ (n+1)]
        push_cast
        field_simp
        ring
      rw [ht]
      change _ = p 0 + a (n+2) * p (n+1)
      linear_combination -a (n+2) * law n
  have hb : Tendsto (fun n => a (n+1) * p n) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have ht := (ha.summable.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)).norm
    rw [norm_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun i => norm_nonneg _) ?_
    intro i
    simp only [Function.comp_apply, sub_zero, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (hp i)]
    have hi : p i ≤ 1 := by
      nlinarith [law i, hp i, hp (i+1), Nat.cast_nonneg (α:=ℝ) i]
    exact mul_le_of_le_one_right (abs_nonneg _) hi
  have hlim := (tendsto_const_nhds (x := p 0)).add hb
  rw [add_zero] at hlim
  exact tendsto_nhds_unique (hlim.congr (fun n => (s n).symm))
    (ha.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2))

lemma same_moments {p v : ℕ → ℝ} (hp : ∀ r, 0 ≤ p r) (hv : ∀ r, 0 ≤ v r)
    (a : ∀ r : ℕ, (r + 2 : ℝ) * p r + p (r+1) = 1)
    (b : ∀ r : ℕ, (r + 2 : ℝ) * v r + v (r+1) = 1) : p = v := by
  funext r
  induction r with
  | zero => rw [moment_zero _ hp a, moment_zero _ hv b]
  | succ r ih => have h := a r; rw [ih] at h; linarith only [h, b r]

lemma extract_moments (P Q : ℕ → ℕ → ℝ)
    (bd : ∀ r n, P r n ∈ Set.Icc (0:ℝ) 1 ∧ Q r n ∈ Set.Icc (0:ℝ) 1)
    (fst : ∀ r : ℕ, Tendsto
      (fun n => (r+1:ℝ) * P r n + P (r+1) n + Q (r+1) n) atTop (𝓝 1))
    (snd : ∀ r : ℕ, Tendsto
      (fun n => (r+1:ℝ) * (Q r n - Q (r+1) n) - P (r+1) n) atTop (𝓝 0))
    (small : ∀ ε : ℝ, 0 < ε → ∃ r, ∀ᶠ n in atTop, Q r n ≤ ε)
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop) :
    ∃ (v : ℕ → ℕ) (p : ℕ → ℝ), (∀ r, 0 ≤ p r) ∧
      (∀ r : ℕ, (r+2:ℝ)*p r + p (r+1) = 1) ∧
      (∀ r, Tendsto (fun n => P r (u (v n))) atTop (𝓝 (p r))) := by
  let x := fun n r => (P r (u n), Q r (u n))
  have hx (n : ℕ) : x n ∈ Set.univ.pi (fun _ : ℕ => Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) :=
    fun r _ => bd r (u n)
  obtain ⟨z, hz, v, hv, hl⟩ := (isCompact_univ_pi
    (fun _ : ℕ => isCompact_Icc.prod isCompact_Icc)).tendsto_subseq hx
  let p := fun r => (z r).1
  let q := fun r => (z r).2
  have lp (r : ℕ) : Tendsto (fun n => P r (u (v n))) atTop (𝓝 (p r)) :=
    (tendsto_pi_nhds.mp hl r).fst_nhds
  have lq (r : ℕ) : Tendsto (fun n => Q r (u (v n))) atTop (𝓝 (q r)) :=
    (tendsto_pi_nhds.mp hl r).snd_nhds
  have hw := hu.comp hv.tendsto_atTop
  have hp (r : ℕ) : 0 ≤ p r := (hz r trivial).1.1
  have hq (r : ℕ) : 0 ≤ q r := (hz r trivial).2.1
  refine ⟨v, p, hp, (force_law p q hp hq ?_ ?_ ?_).1, lp⟩
  · intro r
    exact tendsto_nhds_unique ((((lp r).const_mul _).add (lp (r+1))).add (lq (r+1)))
      ((fst r).comp hw)
  · intro r
    exact sub_eq_zero.mp (tendsto_nhds_unique
      ((((lq r).sub (lq (r+1))).const_mul _).sub (lp (r+1))) ((snd r).comp hw))
  · intro ε he
    obtain ⟨r, hr⟩ := small ε he
    exact ⟨r, le_of_tendsto (lq r) (hw.eventually hr)⟩

lemma moment_limits (P Q : ℕ → ℕ → ℝ)
    (bd : ∀ r n, P r n ∈ Set.Icc (0:ℝ) 1 ∧ Q r n ∈ Set.Icc (0:ℝ) 1)
    (fst : ∀ r : ℕ, Tendsto
      (fun n => (r+1:ℝ) * P r n + P (r+1) n + Q (r+1) n) atTop (𝓝 1))
    (snd : ∀ r : ℕ, Tendsto
      (fun n => (r+1:ℝ) * (Q r n - Q (r+1) n) - P (r+1) n) atTop (𝓝 0))
    (small : ∀ ε : ℝ, 0 < ε → ∃ r, ∀ᶠ n in atTop, Q r n ≤ ε) :
    ∃ p : ℕ → ℝ, (∀ r, 0 ≤ p r) ∧
      (∀ r : ℕ, (r+2:ℝ)*p r + p (r+1) = 1) ∧
      (∀ r, Tendsto (P r) atTop (𝓝 (p r))) := by
  have ex := extract_moments P Q bd fst snd small
  obtain ⟨_, p, hp, a, _⟩ := ex id tendsto_id
  refine ⟨p, hp, a, fun r => tendsto_of_subseq_tendsto ?_⟩
  intro u hu
  obtain ⟨v, w, hw, b, l⟩ := ex u hu
  rw [same_moments hp hw a b]
  exact ⟨v, l r⟩

section Averages

variable (av : (ℕ → Prop) → ℕ → ℝ)
    (ha : ∀ u n, av u n = (∑ i ∈ range n, if u i then (1:ℝ) else 0) / n)

include ha

lemma avg_bd (u : ℕ → Prop) (n : ℕ) : av u n ∈ Set.Icc (0:ℝ) 1 := by
  rw [ha, sum_boole]
  constructor
  · positivity
  · by_cases h : n = 0
    · simp [h]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
    rw [one_mul]
    exact_mod_cast (card_filter_le (range n) u).trans (le_of_eq (card_range n))

lemma avg_union {u v w : ℕ → Prop} (hu : ∀ i, u i ↔ v i ∨ w i)
    (hd : ∀ i, v i → ¬ w i) (n : ℕ) : av u n = av v n + av w n := by
  rw [ha, ha, ha, ← add_div, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : v i
  · simp [hu, h, hd i h]
  · simp [hu, h]

lemma avg_not (u : ℕ → Prop) {n : ℕ} (hn : 0 < n) :
    av (fun i => ¬u i) n = 1 - av u n := by
  have hh := avg_union av ha (u:=fun _ => True) (v:=fun i => ¬u i) (w:=u)
    (fun i => by tauto) (fun _ h => h) n
  rw [eq_sub_iff_add_eq, ← hh, ha]
  simp [hn.ne']

lemma avg_diff {u v w : ℕ → Prop} (hu : ∀ i, ¬w i → (u i ↔ v i))
    (n : ℕ) : |av u n - av v n| ≤ av w n := by
  rw [ha, ha, ha, ← sub_div, abs_div, Nat.abs_cast, ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro i _
  by_cases hw : w i
  · by_cases h : u i <;> by_cases k : v i <;> norm_num [h, k, hw]
  · simp [hw, hu i hw]

lemma avg_shift (u : ℕ → Prop) (k : ℕ) :
    Tendsto (fun n => av (fun i => u (i+k)) n - av u n) atTop (𝓝 0) := by
  let a := fun i => if u i then (1:ℝ) else 0
  have bd (j : ℕ) : (∑ i ∈ range k, a (j+i)) ∈ Set.Icc (0:ℝ) k := by
    constructor
    · exact sum_nonneg fun i _ => by unfold a; split <;> norm_num
    · calc
        _ ≤ ∑ _i ∈ range k, (1:ℝ) :=
          sum_le_sum fun i _ => by unfold a; split <;> norm_num
        _ = _ := by simp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (k:ℝ)) (fun n => norm_nonneg _) ?_
  intro n
  simp only [sub_zero, Real.norm_eq_abs, ha, ← sub_div, abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change |(∑ i ∈ range n, a (i+k)) - ∑ i ∈ range n, a i| ≤ _
  have d := sum_range_add a k n
  rw [Nat.add_comm k n, sum_range_add a n k] at d
  simp_rw [add_comm k] at d
  have u0 := bd 0
  simp only [zero_add] at u0
  exact abs_le.mpr ⟨by linarith only [d, u0.2, (bd n).1],
    by linarith only [d, u0.1, (bd n).2]⟩

end Averages

lemma avg_approx (av : (ℕ → Prop) → ℕ → ℝ)
    (ha : ∀ u n, av u n = (∑ i ∈ range n, if u i then (1:ℝ) else 0) / n)
    (u m : ℕ → Prop) (r : ℕ) (bad v : ℕ → ℕ → Prop)
    (small : ∀ ε : ℝ, 0 < ε → ∃ h, ∀ᶠ n in atTop, av (bad h) n ≤ ε)
    (agr : ∀ h i, ¬bad h i → (u i ↔ v h i))
    (loc : ∀ h, Tendsto (fun n =>
      (r+1:ℝ) * av (fun i => v h i ∧ m i) n - av (v h) n) atTop (𝓝 0)) :
    Tendsto (fun n => (r+1:ℝ) * av (fun i => u i ∧ m i) n - av u n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let d : ℝ := ε / 2 / (r+2:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hmul : ((r:ℝ)+2)*d = ε / 2 := by unfold d; field_simp
  obtain ⟨h, hh⟩ := small d hd
  filter_upwards [hh, Metric.tendsto_nhds.mp (loc h) _ (half_pos he)] with n hn ht
  rw [Real.dist_eq, sub_zero] at ht ⊢
  have x := (avg_diff av ha (agr h) n).trans hn
  have y := (avg_diff av ha (u:=fun i => u i ∧ m i) (v:=fun i => v h i ∧ m i)
    (w:=bad h) (fun i hi => and_congr (agr h i hi) Iff.rfl) n).trans hn
  have z' := abs_le.mp y
  have zz := mul_le_mul_of_nonneg_left z'.1 (show (0:ℝ) ≤ r+1 by positivity)
  have zzz := mul_le_mul_of_nonneg_left z'.2 (show (0:ℝ) ≤ r+1 by positivity)
  rw [abs_lt] at ht ⊢
  rw [abs_le] at x
  constructor <;> linarith

/- In the applications S p t means that gap p exceeds gap p+1,
   which in turn dominates every subsequent gap through t.
   B r i says some p < i satisfies S p (i+r). A cut at i occurs
   exactly when B 0 i fails. P r i also requires the cut gap to
   exceed the next r gaps. -/
section Gaps

variable (g : ℕ → ℕ)
    (S : ℕ → ℕ → Prop)
    (hs : ∀ p t, S p t ↔ g (p+1) < g p ∧ ∀ j, p+1 < j → j ≤ t → g j ≤ g (p+1))
    (B P : ℕ → ℕ → Prop)
    (hb : ∀ r i, B r i ↔ ∃ p, p < i ∧ S p (i+r))
    (hp : ∀ r i, P r i ↔ ¬B 0 i ∧ ∀ j, i < j → j ≤ i+r → g j < g i)

include hs

/- A pair starting inside an older span cannot extend it. -/
lemma absorb (p i t : ℕ) (hpi : p < i) (h : S p i) (hi : S i t) :
    S p t := by
  rw [hs] at h hi ⊢
  have ha : g i ≤ g (p+1) := by
    rcases Nat.eq_or_lt_of_le hpi with e|e
    · rw [← e]
    exact h.2 _ e le_rfl
  refine ⟨h.1, fun j hj ht => ?_⟩
  by_cases e : j ≤ i
  · exact h.2 j hj e
  by_cases e' : j = i+1
  · exact e'.symm ▸ (hi.1.le.trans ha)
  exact (hi.2 _ (by omega) ht).trans (hi.1.le.trans ha)

include hb

lemma prior (r i : ℕ) (h : B r i) : B 0 i := by
  obtain ⟨p,hp,hh⟩ := (hb r i).mp h
  rw [hs] at hh
  exact (hb _ _).mpr ⟨p,hp,(hs _ _).mpr ⟨hh.1,fun j hj e => hh.2 j hj (by omega)⟩⟩

include hp

lemma next_cover (r i : ℕ) :
    B r (i+1) ↔ B (r+1) i ∨
      (P (r+1) i ∧ ∀ k, i+1 < k → k ≤ i+r+1 → g k ≤ g (i+1)) := by
  have hti : i+1+r = i+(r+1) := by omega
  rw [hb r, hti, hb (r+1), hp]
  constructor
  · rintro ⟨p, hi, hh⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · subst p
      by_cases h : B 0 i
      · obtain ⟨p, hi, he⟩ := (hb _ _).mp h
        exact Or.inl ⟨p,hi,absorb g S hs p i _ hi he hh⟩
      rw [hs] at hh
      refine Or.inr ⟨⟨h, fun j hj he => ?_⟩, fun k hk he => hh.2 k hk (by omega)⟩
      by_cases e : j = i+1
      · exact e.symm ▸ hh.1
      exact lt_of_le_of_lt (hh.2 _ (by omega) he) hh.1
    · exact Or.inl ⟨p,e,hh⟩
  · rintro (⟨p, hi, hh⟩|⟨⟨_, hh⟩, he⟩)
    · exact ⟨p, by omega, hh⟩
    · exact ⟨i,by omega,(hs _ _).mpr ⟨hh _ (by omega) (by omega),
        fun j hj ht => he j hj (by omega)⟩⟩

lemma next_cut (r i : ℕ) :
    P r (i+1) ↔ ¬ (B (r+1) i ∨ P (r+1) i) ∧
      ∀ k, i+1 < k → k ≤ i+r+1 → g k < g (i+1) := by
  rw [hp r, show i+1+r = i+r+1 by omega, hp (r+1)]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨?_,h⟩
    rintro (he|⟨_,he⟩)
    · obtain ⟨p, hi, hx⟩ := (hb _ _).mp he
      rw [hs] at hx
      exact hn ((hb _ _).mpr ⟨p, by omega, (hs _ _).mpr
        ⟨hx.1,fun j hj ht => hx.2 j hj (by omega)⟩⟩)
    · exact hn ((hb _ _).mpr ⟨i,by omega,(hs _ _).mpr
        ⟨he _ (by omega) (by omega),fun j hj ht => by omega⟩⟩)
  · rintro ⟨hn, h⟩
    refine ⟨fun hc => ?_,h⟩
    obtain ⟨p, hi, hx⟩ := (hb _ _).mp hc
    have hai (p : ℕ) (he : p < i) (hh : S p (i+1)) : False := by
      rw [hs] at hh
      apply hn
      left
      refine (hb _ _).mpr ⟨p, he, (hs _ _).mpr ⟨hh.1, fun j hj ht => ?_⟩⟩
      by_cases e : j ≤ i+1
      · exact hh.2 j hj e
      exact (h j (by omega) (by omega)).le.trans (hh.2 _ (by omega) le_rfl)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · subst p
      by_cases h0 : B 0 i
      · obtain ⟨a, ha, hb'⟩ := (hb _ _).mp h0
        exact hai a ha (absorb g S hs a i _ ha hb' hx)
      apply hn
      right
      rw [hs] at hx
      refine ⟨h0, fun j hj ht => ?_⟩
      by_cases e : j = i+1
      · exact e.symm ▸ hx.1
      exact (h j (by omega) (by omega)).trans hx.1
    exact hai p e hx

variable (av : (ℕ → Prop) → ℕ → ℝ)
    (ha : ∀ u n, av u n = (∑ i ∈ range n, if u i then (1:ℝ) else 0) / n)
    (rank : ∀ (h r : ℕ) (U : ℕ → Prop),
      (∀ i j : ℕ, h ≤ i → h ≤ j →
        (∀ a b : ℕ, a ≤ h → b ≤ h → (g (i-a) ≤ g (i-b) ↔ g (j-a) ≤ g (j-b))) →
        (∀ a : ℕ, a ≤ h → ∀ R : ℕ → ℕ → Prop, R = (· < ·) ∨ R = (· ≤ ·) →
          ((∀ k, i < k → k ≤ i+r+1 → R (g k) (g (i-a))) ↔
           (∀ k, j < k → k ≤ j+r+1 → R (g k) (g (j-a))))) →
        (U i ↔ U j)) →
      ∀ R : ℕ → ℕ → Prop, R = (· < ·) ∨ R = (· ≤ ·) →
      Tendsto (fun n => (r+1:ℝ) * av (fun i => U i ∧
        ∀ k, i+1 < k → k ≤ i+r+1 → R (g k) (g (i+1))) n - av U n) atTop (𝓝 0))
    (tail : ∀ ε : ℝ, 0 < ε → ∃ h : ℕ, ∀ᶠ n in atTop,
      av (fun i => ∃ p, p+h < i ∧ g (p+1) < g p ∧
        ∀ j, p+1 < j → j ≤ i → g j ≤ g (p+1)) n ≤ ε)

include ha rank tail

/- Test the future peak only against comparisons in a finite past.
   Outside the exceptional set the restricted tests agree exactly. -/
lemma rates (r : ℕ) :
    Tendsto (fun n => (r+1:ℝ) * av (fun i => P r (i+1)) n -
      av (fun i => ¬(B (r+1) i ∨ P (r+1) i)) n) atTop (𝓝 0) ∧
    Tendsto (fun n => (r+1:ℝ) * av (fun i => P (r+1) i ∧
      ∀ k, i+1 < k → k ≤ i+r+1 → g k ≤ g (i+1)) n - av (P (r+1)) n) atTop (𝓝 0) := by
  let bad := fun h i => ∃ p : ℕ, p+h < i ∧ g (p+1) < g p ∧
    ∀ j, p+1 < j → j ≤ i → g j ≤ g (p+1)
  let D := fun (h t i : ℕ) => ∃ a : ℕ, a < h ∧ a < i ∧
    g (i-a) < g (i-(a+1)) ∧ (∀ b, b < a → g (i-b) ≤ g (i-a)) ∧
    ∀ k, i < k → k ≤ i+t → g k ≤ g (i-a)
  let F := fun (h i : ℕ) => ¬D h 0 i ∧ ∀ k, i < k → k ≤ i+r+1 → g k < g i
  have db (h t i : ℕ) (hi : ¬bad h i) : B t i ↔ D h t i := by
    rw [hb]
    constructor
    · rintro ⟨p, hpi, hh⟩
      rw [hs] at hh
      have he : i ≤ p+h := by
        by_contra! e
        exact hi ⟨p,e,hh.1,fun j hj ht => hh.2 j hj (by omega)⟩
      refine ⟨i-(p+1),by omega,by omega,?_⟩
      rw [show i-(i-(p+1)) = p+1 by omega, show i-(i-(p+1)+1) = p by omega]
      exact ⟨hh.1,fun b hbb => hh.2 _ (by omega) (by omega),
        fun k hk ht => hh.2 _ (by omega) ht⟩
    · rintro ⟨a, _, ai, ga, prev, fut⟩
      refine ⟨i-(a+1),by omega,(hs _ _).mpr ?_⟩
      rw [show i-(a+1)+1 = i-a by omega]
      refine ⟨ga,fun j hj ht => ?_⟩
      by_cases e : i < j
      · exact fut j e ht
      have hey := prev (i-j) (by omega)
      rwa [show i-(i-j) = j by omega] at hey
  have fp (h i : ℕ) (hi : ¬bad h i) : P (r+1) i ↔ F h i := by
    rw [hp, db h 0 i hi, ← Nat.add_assoc]
  have transport (h i j : ℕ) (hi : h ≤ i) (hj : h ≤ j)
      (ord : ∀ a b : ℕ, a ≤ h → b ≤ h → (g (i-a) ≤ g (i-b) ↔ g (j-a) ≤ g (j-b)))
      (fut : ∀ a : ℕ, a ≤ h → ∀ R : ℕ → ℕ → Prop, R = (· < ·) ∨ R = (· ≤ ·) →
        ((∀ k, i < k → k ≤ i+r+1 → R (g k) (g (i-a))) ↔
         (∀ k, j < k → k ≤ j+r+1 → R (g k) (g (j-a))))) :
      (D h (r+1) i ↔ D h (r+1) j) ∧ (F h i ↔ F h j) := by
    have d (t : ℕ) (ht : t = 0 ∨ t = r+1) : D h t i ↔ D h t j := by
      apply exists_congr
      intro a
      refine and_congr_right fun ah => ?_
      have a1 := ord (a+1) a (by omega) (by omega)
      have a2 : g (i-a) < g (i-(a+1)) ↔ g (j-a) < g (j-(a+1)) := by
        simp only [← not_le, a1]
      have a3 : (∀ b, b < a → g (i-b) ≤ g (i-a)) ↔
          ∀ b, b < a → g (j-b) ≤ g (j-a) :=
        forall_congr' fun b => forall_congr' fun hb' => ord b a (by omega) (by omega)
      refine and_congr (by omega) (and_congr a2 (and_congr a3 ?_))
      rcases ht with e|e
      · subst t
        exact iff_of_true (fun k hk he => False.elim (by omega))
          (fun k hk he => False.elim (by omega))
      · subst t
        simpa only [Nat.add_assoc] using fut a (by omega) (· ≤ ·) (Or.inr rfl)
    refine ⟨d _ (Or.inr rfl), and_congr (not_congr (d _ (Or.inl rfl))) ?_⟩
    simpa only [Nat.sub_zero] using fut 0 (Nat.zero_le _) (· < ·) (Or.inl rfl)
  constructor
  · let u := fun i => ¬(B (r+1) i ∨ P (r+1) i)
    let v := fun h i => ¬(D h (r+1) i ∨ F h i)
    let m := fun i => ∀ k, i+1 < k → k ≤ i+r+1 → g k < g (i+1)
    have eq : (fun i => P r (i+1)) = (fun i => u i ∧ m i) :=
      funext fun i => propext (next_cut g S hs B P hb hp r i)
    rw [eq]
    refine avg_approx av ha u m r bad v tail (fun h i hi =>
      not_congr (or_congr (db h _ i hi) (fp h i hi))) ?_
    intro h
    refine rank h r (v h) ?_ (· < ·) (Or.inl rfl)
    intro i j hi hj ho hf
    obtain ⟨a,b⟩ := transport h i j hi hj ho hf
    exact not_congr (or_congr a b)
  · refine avg_approx av ha (P (r+1)) _ r bad F tail fp ?_
    intro h
    refine rank h r (F h) ?_ (· ≤ ·) (Or.inr rfl)
    exact fun i j hi hj ho hf => (transport h i j hi hj ho hf).2

/- A strict first maximum above the old bound gives a cut. A
   weak first maximum below a cut gap starts a new covering span.
   Shifting the counts by one position costs at most 1/n. -/
lemma balances :
    ∃ p : ℕ → ℝ, (∀ r, 0 ≤ p r) ∧
      (∀ r : ℕ, (r+2:ℝ)*p r + p (r+1) = 1) ∧
      (∀ r, Tendsto (av (P r)) atTop (𝓝 (p r))) := by
  refine moment_limits (fun r => av (P r)) (fun r => av (B r))
    (fun r n => ⟨avg_bd av ha _ _, avg_bd av ha _ _⟩) ?_ ?_ ?_
  · intro r
    have l := (rates g S hs B P hb hp av ha rank tail r).1
    have d := (avg_shift av ha (P r) 1).const_mul ((r:ℝ)+1)
    have h := (l.sub d).add_const 1
    rw [mul_zero, sub_zero, zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have a := avg_union av ha (u:=fun i => B (r+1) i ∨ P (r+1) i)
      (v:=B (r+1)) (w:=P (r+1)) (fun _ => Iff.rfl)
      (fun i he hx => ((hp _ _).mp hx).1 (prior g S hs B hb _ _ he)) n
    rw [avg_not av ha _ hn, a]
    ring
  · intro r
    have l := (rates g S hs B P hb hp av ha rank tail r).2
    have d := (avg_shift av ha (B r) 1).const_mul ((r:ℝ)+1)
    have h := l.sub d
    rw [mul_zero, sub_zero] at h
    apply h.congr
    intro n
    have a := avg_union av ha (next_cover g S hs B P hb hp r)
      (fun i he hx => ((hp _ _).mp hx.1).1 (prior g S hs B hb _ _ he)) n
    rw [a]
    ring
  · intro ε he
    obtain ⟨h, hh⟩ := tail _ (half_pos he)
    let bad := fun i => ∃ p : ℕ, p+h < i ∧ g (p+1) < g p ∧
      ∀ j, p+1 < j → j ≤ i → g j ≤ g (p+1)
    refine ⟨h, ?_⟩
    filter_upwards [hh, (avg_shift av ha bad h).eventually
      (gt_mem_nhds (half_pos he))] with n hn ht
    have le : av (B h) n ≤ av (fun i => bad (i+h)) n := by
      rw [ha,ha]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro i _
      by_cases hy : B h i
      · obtain ⟨p,hi,hx⟩ := (hb _ _).mp hy
        have he' : bad (i+h) := ⟨p,by omega,(hs _ _).mp hx⟩
        simp [hy,he']
      · simp only [hy, if_false]
        split <;> norm_num
    change av bad n ≤ ε / 2 at hn
    change av (fun i => bad (i+h)) n - av bad n < ε / 2 at ht
    linarith only [le, hn, ht]

end Gaps

lemma avg_hits (av : (ℕ → Prop) → ℕ → ℝ)
    (ha : ∀ u n, av u n = (∑ i ∈ range n, if u i then (1:ℝ) else 0) / n)
    (u : ℕ → Prop) (p : ℝ) (hp : 0 < p) (hl : Tendsto (av u) atTop (𝓝 p)) (k : ℕ) :
    ∃ i, k < i ∧ u i := by
  by_contra! h
  have a := (avg_shift av ha u (k+1)).add hl
  rw [zero_add] at a
  have hh : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 p) := by
    apply a.congr
    intro n
    rw [sub_add_cancel, ha]
    simp [show ∀ i, ¬u (i+(k+1)) from fun i => h _ (by omega)]
  exact hp.ne' (tendsto_nhds_unique hh tendsto_const_nhds)

section Cuts

variable (g : ℕ → ℕ) (S : ℕ → ℕ → Prop)
    (hs : ∀ p t, S p t ↔ g (p+1) < g p ∧ ∀ j, p+1 < j → j ≤ t → g j ≤ g (p+1))
    (C : ℕ → Prop) (hc : ∀ i, C i ↔ ¬ ∃ p, p < i ∧ S p i)
include hs hc

lemma span_first (i j : ℕ) (ci : C i) (hij : i < j)
    (hn : ∀ k, i < k → k < j → ¬C k) (h : ¬ C j) : S i j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨p, hp, hsp⟩ := not_not.mp (mt (hc j).mpr h)
    rcases lt_trichotomy p i with he|he|he
    · apply False.elim
      apply (hc i).mp ci
      rw [hs] at hsp
      exact ⟨p,he,(hs _ _).mpr ⟨hsp.1,fun k hk ht => hsp.2 k hk (by omega)⟩⟩
    · exact he ▸ hsp
    · exact absorb g S hs i p j he
        (ih p hp he (fun k hk ht => hn k hk (ht.trans hp)) (hn p he hp)) hsp

lemma cut_sequence (hu : ∀ k, ∃ i, k < i ∧ C i) :
    ∃ c : ℕ → ℕ, c 0 = 0 ∧ (∀ n, C (c n)) ∧
      (∀ n, c n < c (n+1)) ∧
      (∀ n k, c n < k → k < c (n+1) → ¬ C k) ∧
      (∀ n k, c n < k → (S (c n) k ↔ k < c (n+1))) := by
  let nxt := fun i => Nat.find (hu i)
  have nx (i : ℕ) : i < nxt i ∧ C (nxt i) := Nat.find_spec (hu i)
  have mn (i k : ℕ) (a : i < k) (d : k < nxt i) : ¬ C k :=
    fun hk => Nat.find_min (hu i) d ⟨a,hk⟩
  let c : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) 0 (fun _ i => nxt i)
  have h (n : ℕ) : c n < c (n+1) ∧ C (c (n+1)) := nx (c n)
  have cc (n : ℕ) : C (c n) := by
    cases n with
    | zero => exact (hc 0).mpr (by simp)
    | succ n => exact (h n).2
  have hn (n k : ℕ) (h1 : c n < k) (h2 : k < c (n+1)) : ¬ C k :=
    mn _ _ h1 h2
  refine ⟨c,rfl,cc,fun n => (h n).1,hn,fun n k hk => ?_⟩
  constructor
  · intro hsk
    by_contra! e
    apply (hc _).mp (cc (n+1))
    rw [hs] at hsk
    exact ⟨_,(h n).1,(hs _ _).mpr ⟨hsk.1, fun j hj ht => hsk.2 j hj (ht.trans e)⟩⟩
  · intro e
    exact span_first g S hs C hc _ _ (cc n) hk
      (fun j hj ht => hn n j hj (ht.trans e)) (hn n k hk e)

end Cuts

lemma build_partition (s : ℕ → ℕ) (S : ℕ → ℕ → Prop)
    (hs : ∀ p t, S p t ↔ gap s (p+1) < gap s p ∧
      ∀ j, p+1 < j → j ≤ t → gap s j ≤ gap s (p+1))
    (c b : ℕ → ℕ) (hc : c 0 = 0) (hb : b 0 = 0) (hb' : ∀ i, b (i+1) = c i+1)
    (inc : ∀ n, c n < c (n+1))
    (span : ∀ n k, c n < k → (S (c n) k ↔ k < c (n+1))) :
    partitionStarts s b := by
  refine ⟨hb, by rw [hb' 0, hc], ?_⟩
  rintro (_|n) hn
  · omega
  change 1 ≤ n+1 at hn
  dsimp only
  rw [hb', hb' (n+1), Nat.add_sub_cancel, Nat.add_sub_cancel]
  refine ⟨by have := inc n; omega, ?_, ?_⟩
  · intro i hi
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    obtain ⟨lt, le⟩ := (hs _ _).mp ((span n i hl).mpr hu)
    by_cases e : i = c n+1
    · subst i; exact ⟨lt,le_rfl⟩
    have hi' := le i (by omega) le_rfl
    exact ⟨lt_of_le_of_lt hi' lt, hi'⟩
  · rintro ⟨lt, le⟩
    apply (lt_irrefl (c (n+1)))
    apply (span n _ (inc n)).mp
    apply (hs _ _).mpr
    have h := inc n
    constructor
    · by_cases he : c (n+1) = c n+1
      · rwa [he] at lt
      exact ((hs _ _).mp ((span n _ (by omega : c n < c n+1)).mpr (by omega))).1
    · intro j hj he
      rcases eq_or_lt_of_le he with e|e
      · exact e.symm ▸ le
      exact ((hs _ _).mp ((span n j (by omega)).mpr e)).2 j hj le_rfl

lemma count_cuts (C : ℕ → Prop) (c b : ℕ → ℕ) (hc : c 0 = 0)
    (hb : b 0 = 0) (hb' : ∀ i, b (i+1) = c i+1)
    (inc : ∀ n, c n < c (n+1))
    (hn : ∀ n k, c n < k → k < c (n+1) → ¬ C k)
    (v : ℕ → Prop) (hv : ∀ i, v i → C i) (n : ℕ) :
    (∑ i ∈ range (b n), if v i then (1:ℝ) else 0) =
      ∑ i ∈ range n, if v (c i) then (1:ℝ) else 0 := by
  induction n with
  | zero => simp [hb]
  | succ n ih =>
    have hbc : b n ≤ c n := by
      cases n with
      | zero => omega
      | succ n => rw [hb']; exact inc n
    rw [hb', ← sum_range_add_sum_Ico _ (le_trans hbc (Nat.le_succ _)), ih, sum_range_succ]
    congr 1
    refine sum_eq_single_of_mem (c n) (mem_Ico.mpr ⟨hbc,by omega⟩) ?_
    intro i hi he
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    have h : ¬v i := by
      intro hh
      cases n with
      | zero => omega
      | succ n =>
        rw [hb'] at hl
        exact hn n i hl (by omega) (hv _ hh)
    simp [h]

/- c i is a gap index. Its successor b (i+1) starts the next block.
   The first b n gap positions contain exactly n cuts, so we can
   sample the gap averages along b and divide by the cut density. -/
lemma per_block (av : (ℕ → Prop) → ℕ → ℝ)
    (ha : ∀ u n, av u n = (∑ i ∈ range n, if u i then (1:ℝ) else 0) / n)
    (C : ℕ → Prop) (c b : ℕ → ℕ) (hc : c 0 = 0)
    (hb : b 0 = 0) (hb' : ∀ i, b (i+1) = c i+1)
    (cc : ∀ n, C (c n)) (inc : ∀ n, c n < c (n+1))
    (hn : ∀ n k, c n < k → k < c (n+1) → ¬ C k)
    (p : ℝ) (pp : 0 < p) (cp : Tendsto (av C) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, (blockLength b i : ℝ)) / n)
      atTop (𝓝 p⁻¹) ∧
    ∀ (v : ℕ → Prop) (x : ℝ), (∀ i, v i → C i) →
      Tendsto (av v) atTop (𝓝 x) →
      Tendsto (av (fun i => v (c i))) atTop (𝓝 (x/p)) := by
  have hbinc (n : ℕ) : b n < b (n+1) := by
    cases n with
    | zero => rw [hb, hb' 0]; omega
    | succ n => rw [hb',hb']; have := inc n; omega
  have lt : StrictMono b := strictMono_nat_of_lt_succ hbinc
  have lim := cp.comp lt.tendsto_atTop
  have eq (n : ℕ) : av C (b n) = n / (b n : ℝ) := by
    rw [ha, count_cuts C c b hc hb hb' inc hn C (fun _ h => h)]
    simp [cc]
  constructor
  · apply (lim.inv₀ pp.ne').congr
    intro n
    rw [Function.comp_apply, eq, inv_div]
    have h (i : ℕ) : (blockLength b i : ℝ) = (b (i+1) : ℝ) - b i :=
      Nat.cast_sub (hbinc i).le
    simp_rw [h]
    rw [sum_range_sub (fun i => (b i : ℝ))]
    simp [hb]
  · intro v x hv hl
    apply ((hl.comp lt.tendsto_atTop).div lim pp.ne').congr'
    filter_upwards [eventually_gt_atTop 0] with n hn'
    have h : (b n : ℝ) ≠ 0 := by exact_mod_cast (show b n ≠ 0 by have := lt hn'; omega)
    rw [Pi.div_apply,Function.comp_apply,Function.comp_apply,eq,ha,
      count_cuts C c b hc hb hb' inc hn v hv,ha]
    exact div_div_div_cancel_right₀ h _ _

lemma length_freq (av : (ℕ → Prop) → ℕ → ℝ)
    (ha : ∀ u n, av u n = (∑ i ∈ range n, if u i then (1:ℝ) else 0) / n)
    (b : ℕ → ℕ) (t : ℕ → ℝ) (p : ℝ) (r : ℕ)
    (ht : ∀ j : ℕ, Tendsto (av (fun i => j < blockLength b (i+1))) atTop (𝓝 (t j / p))) :
    Tendsto (frequency b (r+1)) atTop (𝓝 ((t r - t (r+1))/p)) := by
  have h (j : ℕ) : Tendsto (av (fun i => j < blockLength b i)) atTop (𝓝 (t j / p)) := by
    have hh := (ht j).sub (avg_shift av ha (fun i => j < blockLength b i) 1)
    rw [sub_zero] at hh
    exact hh.congr (fun i => sub_sub_cancel _ _)
  rw [sub_div]
  apply ((h r).sub (h (r+1))).congr
  intro n
  have ht' := avg_union av ha (u:=fun i => r < blockLength b i)
    (v:=fun i => blockLength b i = r+1) (w:=fun i => r+1 < blockLength b i)
    (fun i => by omega) (fun i hi => by omega) n
  rw [ht', add_sub_cancel_right]
  have eq (u : ℕ → Prop) : av u n = ((range n).filter u).card / (n:ℝ) := by
    rw [ha, sum_boole]
  rw [eq]
  unfold frequency
  congr 2
  apply congrArg Finset.card
  ext i
  simp

lemma moment_pos {p : ℕ → ℝ} (hp : ∀ r, 0 ≤ p r)
    (law : ∀ r : ℕ, (r+2:ℝ)*p r+p (r+1) = 1) (r : ℕ) : 0 < p r := by
  by_contra! h
  have he := le_antisymm h (hp r)
  have a := law r
  rw [he, mul_zero, zero_add] at a
  have b := law (r+1)
  rw [a, mul_one] at b
  linarith only [b, hp (r+2), Nat.cast_nonneg (α:=ℝ) (r+1)]

lemma ex_tail (p t : ℕ → ℝ) (tp : t 0 = p 0)
    (tn : ∀ r : ℕ, (r+1:ℝ)*t (r+1) = p (r+1))
    (s : ℕ → ℕ) (g : ℕ → ℕ) (hg : g = gap s)
    (S : ℕ → ℕ → Prop)
    (hs : ∀ p t, S p t ↔ g (p+1) < g p ∧ ∀ j, p+1 < j → j ≤ t → g j ≤ g (p+1))
    (B P : ℕ → ℕ → Prop)
    (hb : ∀ r i, B r i ↔ ∃ p, p < i ∧ S p (i+r))
    (hp : ∀ r i, P r i ↔ ¬B 0 i ∧ ∀ j, i < j → j ≤ i+r → g j < g i)
    (av : (ℕ → Prop) → ℕ → ℝ)
    (ha : ∀ u n, av u n = (∑ i ∈ range n, if u i then (1:ℝ) else 0) / n)
    (rank : ∀ (h r : ℕ) (U : ℕ → Prop),
      (∀ i j : ℕ, h ≤ i → h ≤ j →
        (∀ a b : ℕ, a ≤ h → b ≤ h → (g (i-a) ≤ g (i-b) ↔ g (j-a) ≤ g (j-b))) →
        (∀ a : ℕ, a ≤ h → ∀ R : ℕ → ℕ → Prop, R = (· < ·) ∨ R = (· ≤ ·) →
          ((∀ k, i < k → k ≤ i+r+1 → R (g k) (g (i-a))) ↔
           (∀ k, j < k → k ≤ j+r+1 → R (g k) (g (j-a))))) →
        (U i ↔ U j)) →
      ∀ R : ℕ → ℕ → Prop, R = (· < ·) ∨ R = (· ≤ ·) →
      Tendsto (fun n => (r+1:ℝ) * av (fun i => U i ∧
        ∀ k, i+1 < k → k ≤ i+r+1 → R (g k) (g (i+1))) n - av U n) atTop (𝓝 0))
    (tail : ∀ ε : ℝ, 0 < ε → ∃ h : ℕ, ∀ᶠ n in atTop,
      av (fun i => ∃ p, p+h < i ∧ g (p+1) < g p ∧
        ∀ j, p+1 < j → j ≤ i → g j ≤ g (p+1)) n ≤ ε)
    (pos : 0 < p 0) (lp : ∀ r, Tendsto (av (P r)) atTop (𝓝 (p r))) :
    ∃ b, partitionStarts s b ∧
      (∀ r : ℕ, Tendsto (frequency b (r+1)) atTop (𝓝 ((t r-t (r+1))/p 0))) ∧
      Tendsto (fun n : ℕ => (∑ i ∈ range n, (blockLength b i : ℝ)) / n) atTop (𝓝 (p 0)⁻¹) := by
  have pc (i : ℕ) : P 0 i ↔ ¬ B 0 i := by
    rw [hp]
    exact and_iff_left (fun j h e => by omega)
  have hc : ∀ i, P 0 i ↔ ¬ ∃ p, p < i ∧ S p i := fun i =>
    (pc i).trans (not_congr (hb 0 i))
  obtain ⟨c,hc0,cc,inc,hn,span⟩ := cut_sequence g S hs (P 0) hc
    (avg_hits av ha _ _ pos (lp 0))
  let b := fun n : ℕ => Nat.casesOn (motive:=fun _ => ℕ) n 0 (fun i => c i+1)
  have hb' (i : ℕ) : b (i+1) = c i+1 := rfl
  obtain ⟨mean, atcut⟩ := per_block av ha (P 0) c b hc0 rfl hb' cc inc hn _ pos (lp 0)
  refine ⟨b, build_partition s S (hg ▸ hs) c b hc0 rfl hb' inc span,
    fun r => length_freq av ha b t _ r ?_, mean⟩
  intro j
  cases j with
  | zero =>
    have eq : (fun i => 0 < blockLength b (i+1)) = (fun i => P 0 (c i)) := by
      funext i
      apply propext
      simp only [blockLength, hb']
      exact iff_of_true (by have := inc i; omega) (cc i)
    rw [eq, tp]
    exact atcut _ _ (fun _ h => h) (lp 0)
  | succ j =>
    let v := fun i => P (j+1) i ∧ ∀ k, i+1 < k → k ≤ i+j+1 → g k ≤ g (i+1)
    have vc (i : ℕ) (h : v i) : P 0 i := (pc i).mpr ((hp _ _).mp h.1).1
    have eq : (fun i => j+1 < blockLength b (i+1)) = (fun i => v (c i)) := by
      funext i
      apply propext
      simp only [blockLength, hb']
      have he : j+1 < c (i+1)+1 - (c i+1) ↔ S (c i) (c i+j+1) := by
        rw [span _ _ (by omega)]
        omega
      rw [he,hs]
      constructor
      · rintro ⟨a,d⟩
        refine ⟨(hp _ _).mpr ⟨(pc _).mp (cc i), fun k hk ht => ?_⟩,d⟩
        by_cases e : k = c i+1
        · exact e.symm ▸ a
        exact lt_of_le_of_lt (d k (by omega) (by omega)) a
      · rintro ⟨a,d⟩
        exact ⟨((hp _ _).mp a).2 _ (by omega) (by omega),d⟩
    rw [eq]
    apply atcut v _ vc
    have h := ((rates g S hs B P hb hp av ha rank tail j).2.add (lp (j+1))).div_const
      ((j:ℝ)+1)
    have dn : (j:ℝ)+1 ≠ 0 := by positivity
    rw [zero_add, ← tn, mul_div_cancel_left₀ _ dn] at h
    apply h.congr
    intro n
    rw [sub_add_cancel,mul_div_cancel_left₀ _ dn]

/- t r is the density of cuts followed by a block longer than r.
   Thus t 0 = p 0 and r * t r = p r for positive r. Differences
   give the individual frequencies after normalization. -/
section Distribution

variable (p t k : ℕ → ℝ)
    (hp : ∀ r, 0 ≤ p r)
    (law : ∀ r : ℕ, (r+2:ℝ)*p r + p (r+1) = 1)
    (tp : t 0 = p 0)
    (tn : ∀ r : ℕ, (r+1:ℝ)*t (r+1) = p (r+1))
    (hk : ∀ r, k (r+1) = (t r - t (r+1))/p 0)

include law tn

lemma tail_identity (r : ℕ) : t (r+2) = p r - p (r+1) := by
  have a := law (r+1)
  have b := tn (r+1)
  push_cast at a b
  apply mul_left_cancel₀ (show (r:ℝ)+2 ≠ 0 by positivity)
  linarith only [law r, a, b]

include hp tp

lemma decreasing (r : ℕ) : t (r+1) < t r := by
  have ht (i : ℕ) : 0 < t (i+1) := by
    apply pos_of_mul_pos_right _ (by positivity : (0:ℝ) ≤ i+1)
    rw [tn]
    exact moment_pos hp law _
  have hd (i : ℕ) : p (i+1) < p i := by
    have h := ht (i+1)
    rw [show i+1+1 = i+2 by rfl, tail_identity p t law tn] at h
    exact sub_pos.mp h
  cases r with
  | zero =>
    have h := tn 0
    norm_num at h
    rw [h, tp]
    exact hd _
  | succ r =>
    have a := tn (r+1)
    push_cast at a
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ r+1)
    linarith only [a, tn r, hd (r+1), ht (r+1)]

include hk

lemma order_constants : k 3 < k 1 ∧ k 1 < k 2 ∧ (∀ i : ℕ, 3 ≤ i → k (i+1) < k i) := by
  have h0 := moment_pos hp law 0
  have gt : (8:ℝ)*p 0 < 3 := by
    rw [moment_zero _ hp law, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    linarith only [Real.exp_one_gt_d9]
  have h1 := tn 0
  have h2 := tail_identity p t law tn 0
  have h3 := tail_identity p t law tn 1
  have e := law 0
  have f := law 1
  norm_num at h1 h2 h3 e f
  refine ⟨?_,?_,?_⟩
  · rw [hk 2, hk 0]
    exact (div_lt_div_iff_of_pos_right h0).mpr (by norm_num; linarith only [h1,h2,h3,e,f,gt,tp])
  · rw [hk 0, hk 1]
    exact (div_lt_div_iff_of_pos_right h0).mpr (by norm_num; linarith only [h1,h2,e,gt,tp])
  · intro i hi
    obtain ⟨r,rfl⟩ : ∃ r, i = r + 2 := ⟨i-2,by omega⟩
    rw [hk (r+2), hk (r+1)]
    apply (div_lt_div_iff_of_pos_right h0).mpr
    have a := tn (r+1)
    have b := tn (r+2)
    push_cast at a b
    have d := decreasing p t hp law tp tn
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ r+1)
    linarith only [tn r,a,b,tail_identity p t law tn (r+1),tail_identity p t law tn (r+2),
      d (r+2),d (r+3)]

lemma mean_constants : (∑' i : ℕ, (i:ℝ) * k i) = Real.exp 1 := by
  have pos := moment_pos hp law 0
  have nn (i : ℕ) : 0 ≤ (i:ℝ) * k i := by
    cases i with
    | zero => simp
    | succ r =>
      rw [hk]
      exact mul_nonneg (by positivity)
        (div_nonneg (sub_nonneg.mpr (decreasing p t hp law tp tn r).le) pos.le)
  have pl : Tendsto p atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat hp ?_
    intro r
    apply (le_div_iff₀ (by positivity : (0:ℝ)<r+1)).mpr
    linarith only [law r,hp r,hp (r+1)]
  have s (n : ℕ) : (∑ i ∈ range (n+1), (i:ℝ) * k i) =
      ((∑ i ∈ range n, t i) - n * t n)/p 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,sum_range_succ,hk]
      push_cast
      ring
  have st (n : ℕ) : (∑ i ∈ range (n+2), t i) = 1 - p n := by
    induction n with
    | zero =>
      have a := tn 0
      have b := law 0
      norm_num at a b
      simp only [sum_range_succ,sum_range_zero,zero_add]
      linarith only [a,b,tp]
    | succ n ih =>
      rw [show n.succ+2=n+2+1 by omega,sum_range_succ,ih,tail_identity p t law tn]
      ring
  apply HasSum.tsum_eq
  apply (hasSum_iff_tendsto_nat_of_nonneg nn _).mpr
  apply (tendsto_add_atTop_iff_nat 3).mp
  have h := (((tendsto_const_nhds (x:=(1:ℝ))).sub pl).sub
    (pl.comp (tendsto_add_atTop_nat 2))).div_const (p 0)
  rw [sub_zero,sub_zero,moment_zero _ hp law,Real.exp_neg,one_div, inv_inv] at h
  apply h.congr
  intro n
  rw [s (n+2),st,Function.comp_apply, moment_zero _ hp law,Real.exp_neg]
  have e := tn (n+1)
  rw [Nat.cast_add, Nat.cast_one] at e
  rw [show ((n+2:ℕ):ℝ) = (n:ℝ)+1+1 by push_cast; ring,e]

end Distribution

lemma from_gaps (s : ℕ → ℕ) (g : ℕ → ℕ) (hg : g = gap s)
    (av : (ℕ → Prop) → ℕ → ℝ)
    (ha : ∀ u n, av u n = (∑ i ∈ range n, if u i then (1:ℝ) else 0) / n)
    (rank : ∀ (h r : ℕ) (U : ℕ → Prop),
      (∀ i j : ℕ, h ≤ i → h ≤ j →
        (∀ a b : ℕ, a ≤ h → b ≤ h → (g (i-a) ≤ g (i-b) ↔ g (j-a) ≤ g (j-b))) →
        (∀ a : ℕ, a ≤ h → ∀ R : ℕ → ℕ → Prop, R = (· < ·) ∨ R = (· ≤ ·) →
          ((∀ k, i < k → k ≤ i+r+1 → R (g k) (g (i-a))) ↔
           (∀ k, j < k → k ≤ j+r+1 → R (g k) (g (j-a))))) →
        (U i ↔ U j)) →
      ∀ R : ℕ → ℕ → Prop, R = (· < ·) ∨ R = (· ≤ ·) →
      Tendsto (fun n => (r+1:ℝ) * av (fun i => U i ∧
        ∀ k, i+1 < k → k ≤ i+r+1 → R (g k) (g (i+1))) n - av U n) atTop (𝓝 0))
    (tail : ∀ ε : ℝ, 0 < ε → ∃ h : ℕ, ∀ᶠ n in atTop,
      av (fun i => ∃ p, p+h < i ∧ g (p+1) < g p ∧
        ∀ j, p+1 < j → j ≤ i → g j ≤ g (p+1)) n ≤ ε) :
    ∃ p : ℕ → ℝ, (∀ r, 0 ≤ p r) ∧
      (∀ r : ℕ, (r+2:ℝ)*p r + p (r+1) = 1) ∧
      (∀ n, ∃ i, n < i ∧ g (i+1) < g i) ∧
      ∀ t : ℕ → ℝ, t 0 = p 0 → (∀ r : ℕ, (r+1:ℝ)*t (r+1) = p (r+1)) →
      ∃ b, partitionStarts s b ∧
        (∀ r : ℕ, Tendsto (frequency b (r+1)) atTop (𝓝 ((t r-t (r+1))/p 0))) ∧
        Tendsto (fun n : ℕ => (∑ i ∈ range n, (blockLength b i : ℝ)) / n)
          atTop (𝓝 (p 0)⁻¹) := by
  let S := fun p t : ℕ => g (p+1) < g p ∧ ∀ j, p+1 < j → j ≤ t → g j ≤ g (p+1)
  let B := fun r i : ℕ => ∃ p, p < i ∧ S p (i+r)
  let P := fun r i : ℕ => ¬B 0 i ∧ ∀ j, i < j → j ≤ i+r → g j < g i
  obtain ⟨p,hn,law,l⟩ := balances g S (fun _ _ => Iff.rfl) B P
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) av ha rank tail
  refine ⟨p,hn,law,?_,fun t tp tn => ex_tail p t tp tn s g hg S (fun _ _ => Iff.rfl)
    B P (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) av ha rank tail (moment_pos hn law 0) l⟩
  intro n
  obtain ⟨i,hi,hh⟩ := avg_hits av ha (P 1) (p 1) (moment_pos hn law 1) (l 1) n
  exact ⟨i,hi,hh.2 _ (by omega) le_rfl⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a381169.main := by
  intro ht hp ut up
  let av := fun (u : ℕ → Prop) (n : ℕ) =>
    (∑ i ∈ range n, if u i then (1:ℝ) else 0) / n
  obtain ⟨p,hn,law,drops,twin⟩ :=
    from_gaps twinMidpoint _ rfl av (fun _ _ => rfl) ht ut
  obtain ⟨w,hw,laww,_,primes⟩ :=
    from_gaps primeAt _ rfl av (fun _ _ => rfl) hp up
  have eq := same_moments hn hw law laww
  subst w
  constructor
  · by_contra h
    have hf : (Set.ofPred isTwinMidpoint).Finite := Set.not_infinite.mp h
    obtain ⟨i, hi, hd⟩ := drops hf.toFinset.card
    have he : twinMidpoint (i+1) = 0 := Nat.nth_of_card_le hf (by omega)
    unfold gap at hd
    rw [he] at hd
    omega
  let t := fun n : ℕ => Nat.casesOn (motive:=fun _ => ℝ) n (p 0)
    (fun i => p (i+1) / ((i:ℝ)+1))
  have tn (r : ℕ) : (r+1:ℝ)*t (r+1) = p (r+1) := by
    change ((r:ℝ)+1) * (p (r+1)/((r:ℝ)+1)) = _
    exact mul_div_cancel₀ _ (by positivity)
  let k := fun n : ℕ => Nat.casesOn (motive:=fun _ => ℝ) n 0
    (fun r => (t r-t (r+1))/p 0)
  have hk (r : ℕ) : k (r+1) = (t r-t (r+1))/p 0 := rfl
  obtain ⟨a,pa,fa,ma⟩ := twin t rfl tn
  obtain ⟨b,pb,fb,_⟩ := primes t rfl tn
  obtain ⟨o₁,o₂,o₃⟩ := order_constants p t k hn law rfl tn hk
  rw [moment_zero p hn law,Real.exp_neg,inv_inv] at ma
  refine ⟨a,b,k,pa,pb,?_,o₁,o₂,o₃,mean_constants p t k hn law rfl tn hk,ma⟩
  rintro (_|i) hi
  · omega
  exact ⟨fa i,fb i⟩

end OMA.R_oeis_a381169_R1

