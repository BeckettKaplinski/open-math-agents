import OMAStatements.S_oeis_a105183_c2

open Filter Set
open scoped Topology
open OMA.S_oeis_a105183_c2

namespace A105183

noncomputable section

def x (n : ℕ) : ℝ := a n + 1 / 2

lemma x_next (n : ℕ) : x (n+1) = x n ^ 2 + 5 / 4 := by
  unfold x
  rw [a]
  push_cast
  ring

lemma x_lower (n : ℕ) : 2 ≤ x n := by
  induction n with
  | zero => norm_num [x, a]
  | succ n ih => rw [x_next]; nlinarith

lemma scale_next (c : ℝ) (n : ℕ) : scale c (n+1) = scale c n ^ 2 := by
  unfold scale
  rw [show n + 1 + 2 = n + 2 + 1 by omega, pow_succ, pow_mul]

def Fits (c : ℝ) : Prop :=
  ∀ n, x n ≤ scale c n ∧ scale c n ≤ x n + 1

/-- 每个闭区间要求第 n 项的误差介于 0 和 1 之间。平方递推使区间逐层嵌套。 -/
lemma exists_scale : ∃ c : ℝ, 1 ≤ c ∧ Fits c := by
  let K (n : ℕ) := Icc (1 : ℝ) 2 ∩ (fun c => scale c n) ⁻¹' Icc (x n) (x n + 1)
  have cont (n : ℕ) : Continuous (fun c => scale c n) := continuous_id.pow _
  have closed (n : ℕ) : IsClosed (K n) :=
    isClosed_Icc.inter (isClosed_Icc.preimage (cont n))
  have step (n : ℕ) : K (n+1) ⊆ K n := by
    rintro c ⟨hc, h₁, h₂⟩
    change x (n+1) ≤ scale c (n+1) at h₁
    change scale c (n+1) ≤ x (n+1) + 1 at h₂
    rw [x_next, scale_next] at h₁ h₂
    have hp : 0 ≤ scale c n := pow_nonneg (zero_le_one.trans hc.1) _
    have hx := x_lower n
    refine ⟨hc, ?_, ?_⟩
    · exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hp (by linarith)
    · exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by linarith : 0 ≤ x n + 1)
        (by nlinarith)
  have upper (n : ℕ) : x n + 1 ≤ scale 2 n := by
    induction n with
    | zero => norm_num [x, a, scale]
    | succ n ih =>
      rw [x_next, scale_next]
      have hx := x_lower n
      exact le_trans (b := (x n + 1)^2) (by nlinarith)
        (pow_le_pow_left₀ (by linarith) ih 2)
  have ne (n : ℕ) : (K n).Nonempty := by
    have h : x n ∈ Icc (scale 1 n) (scale 2 n) := by
      constructor
      · simpa [scale] using (show (1 : ℝ) ≤ x n by linarith [x_lower n])
      · linarith [upper n]
    obtain ⟨c, hc, he⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
      (cont n).continuousOn h
    change scale c n = x n at he
    exact ⟨c, hc, he.ge, by change scale c n ≤ x n + 1; linarith⟩
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K step ne (isCompact_Icc.of_isClosed_subset (closed 0) inter_subset_left) closed
  have hm := mem_iInter.mp hc
  exact ⟨c, (hm 0).1.1, fun n => (hm n).2⟩

/-- 第八项给出的区间足够窄。清除分母后，两端只需比较自然数。 -/
lemma decimal_window {c : ℝ} (hc : 1 ≤ c) (hf : Fits c) :
    (decimalDigits : ℝ) / 10^102 ≤ c ∧ c < ((decimalDigits : ℝ) + 1) / 10^102 := by
  have ten : (0 : ℝ) < 10 := by norm_num
  have hnz : (0 : ℝ) < (10^102)^1024 := pow_pos (pow_pos ten _) _
  have h₁ : decimalDigits ^ 1024 ≤ a 8 * (10^102)^1024 := by decide +kernel
  have h₂ : (a 8 + 2) * (10^102)^1024 < (decimalDigits + 1) ^ 1024 := by decide +kernel
  have h₃ : (decimalDigits : ℝ)^1024 ≤ (a 8 : ℝ) * (10^102)^1024 := by
    exact_mod_cast h₁
  have h₄ : ((a 8 : ℝ) + 2) * (10^102)^1024 < ((decimalDigits : ℝ) + 1)^1024 := by
    exact_mod_cast h₂
  obtain ⟨hl, hu⟩ := hf 8
  change x 8 ≤ c ^ 1024 at hl
  change c ^ 1024 ≤ x 8 + 1 at hu
  have low : (a 8 : ℝ) ≤ c^1024 := le_trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1/2)) hl
  have high : c^1024 ≤ (a 8 : ℝ) + 2 := by
    apply hu.trans
    unfold x
    linarith only
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 1024 ≠ 0) (zero_le_one.trans hc)
    rw [div_pow, div_le_iff₀ hnz]
    exact h₃.trans (mul_le_mul_of_nonneg_right low hnz.le)
  · by_contra! hn
    have hd : (0 : ℝ) ≤ ((decimalDigits : ℝ) + 1) / 10^102 :=
      div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (pow_nonneg ten.le _)
    have h := pow_le_pow_left₀ hd hn 1024
    rw [div_pow, div_le_iff₀ hnz] at h
    exact (not_le_of_gt h₄) (h.trans (mul_le_mul_of_nonneg_right high hnz.le))

abbrev SeqR := ℕ → ℝ

def shift (u : SeqR) : SeqR := fun n => u (n+1)

def evenPart (b : SeqR) : SeqR :=
  fun k => if k % 2 = 0 then b (k/2) else 0

def conv (b d : SeqR) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), b i * d (k-i)

/-- 由 2H(n) = 5/4 + (H(n)² + H(n+1)) / d(n)² 逐阶确定系数。 -/
def B : ℕ → ℝ
  | 0 => 5/8
  | k+1 => ((∑ i ∈ Finset.range (k+1), B (min i k) * B (k-i)) +
      (if k % 2 = 0 then B (k/2) else 0)) / 2
termination_by k => k
decreasing_by all_goals omega

lemma B_step (k : ℕ) : B (k+1) = (conv B B k + evenPart B k) / 2 := by
  rw [B]
  unfold conv evenPart
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  rw [min_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

def rest : SeqR := fun j => B (j+7)

lemma coefficients : coeff rest = B := by
  funext j
  rcases j with _ | _ | _ | _ | _ | _ | _ | j
  case succ.succ.succ.succ.succ.succ.succ => rfl
  all_goals norm_num [coeff, B, Finset.sum_range_succ, min_def]

/-- 去掉首项后，乘上 D（在本题中为 d²）。 -/
def peel (D f : SeqR) (b : ℝ) : SeqR := fun n => (f n - b) * D n

/-- 依次取前 k 个系数，每步都要求相应的归一化余项有指定的极限。 -/
def Exp (D : SeqR) : ℕ → SeqR → SeqR → Prop
  | 0, _, _ => True
  | k+1, f, b => Tendsto f atTop (𝓝 (b 0)) ∧ Exp D k (peel D f (b 0)) (shift b)

variable {D f g b u : SeqR} {k : ℕ}

lemma Exp.drop (h : Exp D (k+1) f b) : Exp D k f b := by
  induction k generalizing f b with
  | zero => trivial
  | succ k ih =>
    rw [Exp] at h ⊢
    exact ⟨h.1, ih h.2⟩

lemma Exp.add (hf : Exp D k f b) (hg : Exp D k g u) :
    Exp D k (fun n => f n + g n) (fun i => b i + u i) := by
  induction k generalizing f b g u with
  | zero => trivial
  | succ k ih =>
    rw [Exp] at hf hg ⊢
    refine ⟨hf.1.add hg.1, ?_⟩
    have he : peel D (fun n => f n + g n) (b 0 + u 0) =
        fun n => peel D f (b 0) n + peel D g (u 0) n := by
      funext n
      unfold peel
      ring
    rw [he]
    exact ih hf.2 hg.2

lemma Exp.smul (a : ℝ) (hf : Exp D k f b) :
    Exp D k (fun n => a * f n) (fun i => a * b i) := by
  induction k generalizing f b with
  | zero => trivial
  | succ k ih =>
    rw [Exp] at hf ⊢
    refine ⟨tendsto_const_nhds.mul hf.1, ?_⟩
    have he : peel D (fun n => a * f n) (a * b 0) =
        fun n => a * peel D f (b 0) n := by
      funext n
      unfold peel
      ring
    rw [he]
    exact ih hf.2

lemma conv_shift (b u : SeqR) :
    shift (conv b u) = fun i => conv (shift b) u i + b 0 * shift u i := by
  funext i
  unfold shift conv
  rw [Finset.sum_range_succ']
  simp only [Nat.add_sub_add_right, Nat.sub_zero]

lemma Exp.mul (hf : Exp D k f b) (hg : Exp D k g u) :
    Exp D k (fun n => f n * g n) (conv b u) := by
  induction k generalizing f b g u with
  | zero => trivial
  | succ k ih =>
    have hg' := hg.drop
    rw [Exp] at hf hg ⊢
    rw [show conv b u 0 = b 0 * u 0 by simp [conv], conv_shift]
    refine ⟨hf.1.mul hg.1, ?_⟩
    have he : peel D (fun n => f n * g n) (b 0 * u 0) =
        fun n => peel D f (b 0) n * g n + b 0 * peel D g (u 0) n := by
      funext n
      unfold peel
      ring
    rw [he]
    exact (ih hf.2 hg').add (hg.2.smul (b 0))

lemma evenPart_shift (b : SeqR) :
    shift (shift (evenPart b)) = evenPart (shift b) := by
  funext i
  unfold shift evenPart
  rw [show i + 1 + 1 = i + 2 by omega, Nat.add_mod_right, Nat.add_div_right _ (by decide : 0 < 2)]

/-- D(n+1) = D(n)²，故平移后的展开在每两项间插入一个零。 -/
lemma Exp.next (hD : Tendsto D atTop atTop) (hp : ∀ n, 0 < D n)
    (hs : ∀ n, D (n+1) = D n ^ 2) (hf : Exp D k f b) :
    Exp D k (shift f) (evenPart b) := by
  induction k generalizing f b with
  | zero => trivial
  | succ k ih =>
    rw [Exp] at hf ⊢
    rw [show evenPart b 0 = b 0 by simp [evenPart]]
    refine ⟨hf.1.comp (tendsto_add_atTop_nat 1), ?_⟩
    cases k with
    | zero => trivial
    | succ k =>
      have h' := (ih hf.2).drop
      have hl := hf.2
      rw [Exp] at hl ⊢
      rw [evenPart_shift, show shift (evenPart b) 0 = 0 by norm_num [shift, evenPart]]
      constructor
      · have lim := (hl.1.comp (tendsto_add_atTop_nat 1)).div_atTop hD
        refine lim.congr' (Eventually.of_forall fun n => ?_)
        change (f (n+1) - b 0) * D (n+1) / D n = (f (n+1) - b 0) * D n
        rw [hs, div_eq_iff (hp n).ne']
        ring
      · have he : peel D (peel D (shift f) (b 0)) 0 = shift (peel D f (b 0)) := by
          funext n
          simp only [peel, shift]
          rw [hs]
          ring
        rw [he]
        exact h'

lemma Exp.remainder (hf : Exp D (k+1) f b) (hp : ∀ n, 0 < D n) :
    Tendsto (fun n => (f n - ∑ i ∈ Finset.range (k+1), b i / D n ^ i) * D n ^ k)
      atTop (𝓝 0) := by
  induction k generalizing f b with
  | zero =>
    rw [Exp] at hf
    simpa using hf.1.sub (tendsto_const_nhds (x := b 0))
  | succ k ih =>
    rw [Exp] at hf
    refine (ih hf.2).congr' (Eventually.of_forall fun n => ?_)
    have he : (∑ i ∈ Finset.range (k+1), b (i+1) / D n ^ (i+1)) * D n =
        ∑ i ∈ Finset.range (k+1), shift b i / D n ^ i := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ, ← div_div, div_mul_cancel₀ _ (hp n).ne']
      rfl
    dsimp only
    rw [Finset.sum_range_succ' (fun i => b i / D n ^ i) (k+1), ← he, pow_succ (D n) k]
    unfold peel
    ring

variable {c : ℝ}

lemma Fits.pos (hf : Fits c) (n : ℕ) : 0 < scale c n :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) ((x_lower n).trans (hf n).1)

lemma scale_large (hc : 1 ≤ c) (hf : Fits c) : Tendsto (scale c) atTop atTop := by
  have h : 1 < c := hc.lt_of_ne fun he => by
    subst c
    have hbad := (x_lower 0).trans (hf 0).1
    norm_num [scale] at hbad
  exact (tendsto_pow_atTop_atTop_of_one_lt h).comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp
      (tendsto_add_atTop_nat 2))

def err (c : ℝ) (n : ℕ) := scale c n - x n
def H (c : ℝ) (n : ℕ) := err c n * scale c n
def weight (c : ℝ) (n : ℕ) := scale c n ^ 2

lemma H_eq (c : ℝ) (n : ℕ) :
    2 * H c n = err c n ^ 2 + err c (n+1) + 5/4 := by
  unfold H err
  rw [scale_next, x_next]
  ring

lemma err_zero (hf : Fits c) (hd : Tendsto (scale c) atTop atTop) :
    Tendsto (err c) atTop (𝓝 0) := by
  have hb (n : ℕ) : 0 ≤ err c n ∧ err c n ≤ 1 :=
    ⟨sub_nonneg.mpr (hf n).1, sub_le_iff_le_add'.mpr (hf n).2⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hd) (fun n => (hb n).1) ?_
  intro n
  apply (le_div_iff₀ (hf.pos n)).mpr
  change H c n ≤ 2
  nlinarith [(hb n).1, (hb n).2, (hb (n+1)).2, H_eq c n]

lemma H_limit (he : Tendsto (err c) atTop (𝓝 0)) :
    Tendsto (H c) atTop (𝓝 (5/8)) := by
  have h := (((he.pow 2).add (he.comp (tendsto_add_atTop_nat 1))).add
    (tendsto_const_nhds (x := (5/4 : ℝ)))).div_const 2
  rw [show ((0 : ℝ)^2 + 0 + 5/4) / 2 = 5/8 by norm_num] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (err c n ^ 2 + err c (n+1) + 5/4) / 2 = H c n
  rw [← H_eq]
  ring

lemma H_peel (c : ℝ) : peel (weight c) (H c) (B 0) =
    fun n => 1/2 * (H c n * H c n + shift (H c) n) := by
  funext n
  unfold peel weight shift
  rw [B]
  have h : H c (n+1) = err c (n+1) * scale c n ^ 2 := by
    unfold H
    rw [scale_next]
  rw [h]
  have hn : H c n * H c n = err c n ^ 2 * scale c n ^ 2 := by
    unfold H
    ring
  rw [hn]
  linear_combination (scale c n ^ 2 / 2) * H_eq c n

lemma H_expansion (hf : Fits c) (hd : Tendsto (scale c) atTop atTop) (k : ℕ) :
    Exp (weight c) k (H c) B := by
  have hD : Tendsto (weight c) atTop atTop := by
    have he : weight c = shift (scale c) := funext fun n => (scale_next c n).symm
    rw [he]
    exact hd.comp (tendsto_add_atTop_nat 1)
  have hp (n : ℕ) : 0 < weight c n := pow_pos (hf.pos n) _
  have hs (n : ℕ) : weight c (n+1) = weight c n ^ 2 := by
    unfold weight
    rw [scale_next]
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [Exp]
    refine ⟨by rw [B]; exact H_limit (err_zero hf hd), ?_⟩
    have hb : shift B = fun i => 1/2 * (conv B B i + evenPart B i) := by
      funext i
      unfold shift
      rw [B_step]
      ring
    rw [H_peel, hb]
    exact ((ih.mul ih).add (ih.next hD hp hs)).smul (1/2)

lemma expansion (hf : Fits c) (hd : Tendsto (scale c) atTop atTop) (k : ℕ) :
    Tendsto (fun n : ℕ =>
      ((a n : ℝ) - truncation rest (scale c n) k) * (scale c n)^(2*k-1))
      atTop (𝓝 0) := by
  cases k with
  | zero =>
    have he := (err_zero hf hd).neg
    rw [neg_zero] at he
    refine he.congr' (Eventually.of_forall fun n => ?_)
    simp only [err, x, truncation, Finset.range_zero, Finset.sum_empty, mul_zero, Nat.zero_sub,
      pow_zero, mul_one]
    ring
  | succ k =>
    have h := ((H_expansion hf hd (k+1)).remainder (fun n => pow_pos (hf.pos n) 2)).neg
    rw [neg_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have hs : (∑ i ∈ Finset.range (k+1), B i / weight c n ^ i) =
        (∑ i ∈ Finset.range (k+1), B i / scale c n ^ (2*i+1)) * scale c n := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      unfold weight
      rw [pow_succ (scale c n) (2*i), pow_mul, ← div_div, div_mul_cancel₀ _ (hf.pos n).ne']
    simp only [truncation, coefficients, hs]
    rw [show 2 * (k+1) - 1 = 2*k+1 by omega, pow_succ, pow_mul]
    unfold H err x weight
    ring

end
end A105183

open A105183

theorem OMA.solution : type_of% @OMA.S_oeis_a105183_c2.main := by
  obtain ⟨c, hc, hf⟩ := exists_scale
  obtain ⟨hl, hu⟩ := decimal_window hc hf
  exact ⟨c, hl, hu, rest, expansion hf (scale_large hc hf)⟩
