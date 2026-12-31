import OMAStatements.S_mse_4398439

-- Credit: @Volkopat (previous Lean proof), @scottypotty62-sketch (new argument and formalization)
-- Source: https://math.stackexchange.com/questions/4398439
-- Four-variable inequality of V. Cîrtoaje and L. Giugiuc.
-- In the coordinates x = 1 / √a, use a pointwise defect bound when x is large.
-- For a small minimum, use two explicit supporting lines on the other three terms.

namespace FourRoots
open Real
noncomputable section

def T (x : ℝ) := x^2 / (1+x^2)
def U (x : ℝ) := 1 / x^2
def C : ℝ := 3 * √2 - 4

lemma c_bounds : 6/25 < C ∧ C < 1/4 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  unfold C
  constructor <;> nlinarith [Real.sqrt_nonneg (2:ℝ)]

lemma support1 (x : ℝ) (hx : 0 < x) :
    9 * √2 / 4 * T x - √2 / 2 ≤ x := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have eq : 4*x*(1+x^2) - 9*√2*x^2 + 2*√2*(1+x^2) =
      (x-√2)^2*(4*x+√2) := by
    linear_combination -(2*x+√2) * h
  have hn := (show 0 ≤ (x-√2)^2*(4*x+√2) by positivity).trans eq.ge
  unfold T
  field_simp
  linarith

lemma support2 (x : ℝ) (hx : 0 < x) :
    1681/640 * T x - 45/128 ≤ x := by
  unfold T
  field_simp
  linarith [show 0 ≤ (4*x-5)^2 * (40*x+9) by positivity]

/-- A uniform scalar estimate at the minimum, using a contact point at √2 or 5/4. -/
lemma small {m a b c : ℝ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : m ≤ 7/16) (hs : T m + T a + T b + T c = 2) :
    3 * √2 < m + a + b + c + C * m^2 := by
  obtain ⟨hl,hu⟩ := c_bounds
  by_cases hm' : m ≤ 3/8
  · have hx : 9 * √2 / 4 * T m < m + C * m^2 := by
      have h₁ : 9 * √2 / 4 ≤ 16/5 := by unfold C at hu; linarith
      have h₂ : (16:ℝ)/5 * T m < m + (6/25)*m^2 := by
        unfold T
        field_simp
        have g : 0 < 1-3*m+m^2 := by nlinarith [sq_nonneg (m-3/8)]
        nlinarith [mul_pos hm g, show 0 < m^4 by positivity]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₁ (by unfold T; positivity))
        (h₂.trans_le (by gcongr))
    linarith only [hx, support1 a ha, support1 b hb, support1 c hc,
      congrArg (fun r => √2 * r) hs]
  · have ht : T m ≤ 112/305 * m := by
      unfold T
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 16-7*m by linarith)]
    have hc' : 3 * √2 < 1061/250 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg (2:ℝ)]
    have hp : (6/25:ℝ)*(3/8)^2 ≤ C*m^2 := by gcongr; linarith
    linarith only [hm', hs, ht, hp, hc', support2 a ha, support2 b hb, support2 c hc]

lemma enough {x : ℝ} (hx : 0 < x) :
    1 - T x ≤ U x ∧ 0 ≤ U x - 3 + 4*T x := by
  unfold T U
  constructor <;> field_simp <;> nlinarith [sq_nonneg (x^2-1)]

/-- In this range the excess over the tangent at 1 controls the denominator defect. -/
lemma large {x S : ℝ} (hx : 7/16 ≤ x) (hS : U x + 1 ≤ S) :
    1/4 * (U x - 3 + 4*T x) ≤ S * (x - 2*T x) := by
  have hp : 0 < x := by linarith
  have hx' : (x+1)^2 ≤ 4*S*x^3 := by
    have h1 : 1+x^2 ≤ S*x^2 := by unfold U at hS; field_simp at hS; linarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hp.le,
      mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg x)]
  unfold U T
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hx' (sq_nonneg (x-1))]

lemma only_one {x : ℝ} (hx : 0 < x) (h : U x - 3 + 4*T x ≤ 0) : x = 1 := by
  unfold U T at h
  field_simp at h
  have g : x^2 = 1 := by
    by_contra hn
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  nlinarith

lemma minimum {m a b c : ℝ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ma : m ≤ a) (mb : m ≤ b) (mc : m ≤ c) (hs : T m + T a + T b + T c = 2) :
    3 * √2 < m + a + b + c + 4*C/(U m + U a + U b + U c) ∨
      (m = 1 ∧ a = 1 ∧ b = 1 ∧ c = 1) := by
  let S := U m + U a + U b + U c
  have pos : 0 < S := by unfold S U; positivity
  by_cases h : m ≤ 7/16
  · left
    apply (small hm ha hb hc h hs).trans_le
    apply add_le_add_right
    have hs' : S ≤ 4/m^2 := by
      have aux : ∀ x : ℝ, m ≤ x → U x ≤ U m := by
        intro x hx
        unfold U
        gcongr
      unfold S
      change _ ≤ 4 / m^2
      rw [show 4/m^2 = 4 * U m by unfold U; ring]
      linarith only [aux _ ma, aux _ mb, aux _ mc]
    rw [le_div_iff₀ pos, mul_assoc, mul_comm (m^2), mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity : 0 < m^2)).mp hs')
      (by linarith [c_bounds.1])
  have hm' := enough hm
  have ha' := enough ha
  have hb' := enough hb
  have hc' := enough hc
  rcases le_or_gt S 4 with he | he
  · right
    unfold S at he
    exact ⟨only_one hm (by linarith), only_one ha (by linarith),
      only_one hb (by linarith), only_one hc (by linarith)⟩
  left
  have h1 : (7:ℝ)/16 ≤ m := le_of_not_ge h
  have h2 := large h1 (show U m + 1 ≤ S by unfold S; linarith [show 0 ≤ T m by unfold T; positivity])
  have h3 := large (h1.trans ma) (show U a + 1 ≤ S by unfold S; linarith [show 0 ≤ T a by unfold T; positivity])
  have h4 := large (h1.trans mb) (show U b + 1 ≤ S by unfold S; linarith [show 0 ≤ T b by unfold T; positivity])
  have h5 := large (h1.trans mc) (show U c + 1 ≤ S by unfold S; linarith [show 0 ≤ T c by unfold T; positivity])
  have h6 : C*(S-4) < S*(m+a+b+c-4) := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right c_bounds.2 (sub_pos.mpr he))
    linarith only [h2, h3, h4, h5, hs, congrArg (fun x => S*x) hs, show S = U m + U a + U b + U c from rfl]
  change 3 * √2 < m+a+b+c+4*C/S
  rw [add_comm (m+a+b+c), ← sub_lt_iff_lt_add, lt_div_iff₀ pos]
  change (3 * √2 - (m+a+b+c))*S < 4*C
  unfold C at *
  linarith only [h6]

lemma coord {a : ℝ} (ha : 0 < a) :
    U (1 / √a) = a ∧ T (1 / √a) = 1 / (1+a) := by
  unfold U T
  rw [div_pow, Real.sq_sqrt ha.le]
  constructor <;> field_simp
  ring

lemma symmetric {x y z w : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (hs : T x + T y + T z + T w = 2) :
    3 * √2 ≤ x+y+z+w+4*C/(U x+U y+U z+U w) := by
  have aux : ∀ {m a b c : ℝ}, 0 < m → 0 < a → 0 < b → 0 < c →
      m ≤ a → m ≤ b → m ≤ c → T m + T a + T b + T c = 2 →
      3 * √2 ≤ m+a+b+c+4*C/(U m+U a+U b+U c) := by
    intro m a b c hm ha hb hc ma mb mc ht
    rcases minimum hm ha hb hc ma mb mc ht with h | ⟨rfl,rfl,rfl,rfl⟩
    · exact h.le
    · unfold U C
      norm_num
  have h : (x ≤ y ∧ x ≤ z ∧ x ≤ w) ∨ (y ≤ x ∧ y ≤ z ∧ y ≤ w) ∨
      (z ≤ x ∧ z ≤ y ∧ z ≤ w) ∨ (w ≤ x ∧ w ≤ y ∧ w ≤ z) := by grind
  rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact aux hx hy hz hw a b c hs
  · simpa only [add_assoc,add_left_comm,add_comm] using aux hy hx hz hw a b c (by linarith)
  · simpa only [add_assoc,add_left_comm,add_comm] using aux hz hx hy hw a b c (by linarith)
  · simpa only [add_assoc,add_left_comm,add_comm] using aux hw hx hy hz a b c (by linarith)

end
end FourRoots

open FourRoots
theorem OMA.solution : type_of% @OMA.S_mse_4398439.main := by
  intro a b c d ha hb hc hd h
  have hp := symmetric (show 0 < 1 / Real.sqrt a by positivity)
    (show 0 < 1 / Real.sqrt b by positivity) (show 0 < 1 / Real.sqrt c by positivity)
    (show 0 < 1 / Real.sqrt d by positivity)
    (by rw [(coord ha).2,(coord hb).2,(coord hc).2,(coord hd).2]; exact h)
  rw [(coord ha).1,(coord hb).1,(coord hc).1,(coord hd).1] at hp
  exact hp
