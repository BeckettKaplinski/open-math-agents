import OMAReductions.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1

/-! Integer offsets of contact points around an off-lattice centre. -/

-- Credit: @charlesbreeze, OpenAI Codex GPT-6 (method, formalization and verification).
-- Credit: Gemini Neon (student proof draft), @0thomas (H3), @derek1403 (R1), @vmancier (statement).
-- Credit: @drdedge (related R2 reduction), Strachan, Bezdek and Reid.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423540
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/truncated-octahedron-clusters-most-contacts.R1.H1.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6ed5501917bb913d50bd3141c489512daf77a14/reductions/truncated-octahedron-clusters-most-contacts.R1.H1.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/374013
-- Source: https://arxiv.org/abs/2609.31331 (Strachan, Conjecture 2)
-- Source: https://github.com/DelicateNorman/pc-90112/blob/main/proof.md
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b864db58482b3641862b6481b14fd8a5d34c57ec/reductions/truncated-octahedron-clusters-most-contacts.R2.lean

open Finset OMA.S_truncated_octahedron_clusters_most_contacts

namespace H3Proof

/-! ### 1. Rounding and Reduction to Integer Offsets in `{-1, 0, 1}^3` -/

/-- The ambient finite box `{-1, 0, 1}^3` of candidate integer offsets `a = z - u`. -/
def box3 : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 3 => ({-1, 0, 1} : Finset ℤ))

lemma mem_box3_iff (a : Fin 3 → ℤ) :
    a ∈ box3 ↔ ∀ i : Fin 3, a i = -1 ∨ a i = 0 ∨ a i = 1 := by
  simp [box3, Fintype.mem_piFinset]

/-- Scaled distance equation: `sqDist x y = 1` becomes `∑ (v_i - a_i)^2 = 2`. -/
lemma scaled_sqDist_eq (x : Fin 3 → ℝ) (u a : Fin 3 → ℤ)
    (v : Fin 3 → ℝ) (hv : ∀ i, v i = Real.sqrt 2 * x i - u i) :
    sqDist x (fun i => ((u i + a i : ℤ) : ℝ) / Real.sqrt 2) = 1 ↔
      ∑ i : Fin 3, (v i - (a i : ℝ)) ^ 2 = 2 := by
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hterm : ∀ i : Fin 3,
      (x i - ((u i + a i : ℤ) : ℝ) / Real.sqrt 2) ^ 2 =
        (v i - (a i : ℝ)) ^ 2 / 2 := by
    intro i
    rw [hv i]
    push_cast
    field_simp [hsq]
    rw [h2]
    ring
  simp only [sqDist, hterm, ← Finset.sum_div]
  constructor <;> intro h <;> linarith

/-- Algebraic rewrite: `∑ (v_i - a_i)^2 = 2` iff `2 ∑ a_i v_i = ∑ v_i^2 + ∑ a_i^2 - 2`. -/
lemma contact_eq_iff (v : Fin 3 → ℝ) (a : Fin 3 → ℤ) :
    ∑ i : Fin 3, (v i - (a i : ℝ)) ^ 2 = 2 ↔
      2 * ∑ i : Fin 3, (a i : ℝ) * v i =
        (∑ i : Fin 3, (v i) ^ 2) + (∑ i : Fin 3, ((a i : ℝ)) ^ 2) - 2 := by
  have h : ∑ i : Fin 3, (v i - (a i : ℝ)) ^ 2 =
      (∑ i : Fin 3, (v i) ^ 2) - 2 * (∑ i : Fin 3, (a i : ℝ) * v i) +
        (∑ i : Fin 3, ((a i : ℝ)) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; congr 1
    apply Finset.sum_congr rfl; intro i _; ring
  rw [h]
  constructor <;> intro H <;> linarith

/-- If `|v_i| ≤ 1/2` and `∑ (v_i - a_i)^2 = 2`, then every `a_i ∈ {-1, 0, 1}`. -/
lemma mem_box3_of_contact (v : Fin 3 → ℝ) (hv : ∀ i, |v i| ≤ 1 / 2)
    (a : Fin 3 → ℤ) (ha : ∑ i : Fin 3, (v i - (a i : ℝ)) ^ 2 = 2) :
    a ∈ box3 := by
  rw [mem_box3_iff]
  intro i
  have hle : (v i - (a i : ℝ)) ^ 2 ≤ 2 := by
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ (v j - (a j : ℝ)) ^ 2 :=
      fun j _ => sq_nonneg _
    calc (v i - (a i : ℝ)) ^ 2
        ≤ ∑ j : Fin 3, (v j - (a j : ℝ)) ^ 2 :=
          Finset.single_le_sum hnonneg (Finset.mem_univ i)
      _ = 2 := ha
  have hvi := abs_le.mp (hv i)
  have habs : |(a i : ℝ)| < 2 := by
    by_contra hge
    push Not at hge
    rcases le_or_gt 0 (a i : ℝ) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hge
      have : (a i : ℝ) - v i ≥ 3 / 2 := by linarith
      nlinarith
    · rw [abs_of_neg hneg] at hge
      have : v i - (a i : ℝ) ≥ 3 / 2 := by linarith
      nlinarith
  have hi_lt : a i < 2 := by exact_mod_cast (abs_lt.mp habs).2
  have hi_gt : -2 < a i := by exact_mod_cast (abs_lt.mp habs).1
  omega

/-- Any `v : Fin 3 → ℝ` can be permuted so that `|v (f 0)| ≥ |v (f 1)| ≥ |v (f 2)|`. -/
lemma exists_perm_abs_antitone (v : Fin 3 → ℝ) :
    ∃ f : Fin 3 ≃ Fin 3, |v (f 2)| ≤ |v (f 1)| ∧ |v (f 1)| ≤ |v (f 0)| := by
  rcases le_total |v 1| |v 0| with h01 | h10
  · rcases le_total |v 2| |v 1| with h12 | h21
    · exact ⟨Equiv.refl _, h12, h01⟩
    rcases le_total |v 2| |v 0| with h02 | h20
    · exact ⟨Equiv.swap 1 2, h21, h02⟩
    · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), h01, h20⟩
  · rcases le_total |v 2| |v 0| with h02 | h20
    · exact ⟨Equiv.swap 0 1, h02, h10⟩
    rcases le_total |v 2| |v 1| with h12 | h21
    · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), h20, h12⟩
    · exact ⟨Equiv.swap 0 2, h10, h21⟩

/-- Normalize `v : Fin 3 → ℝ` by a signed permutation to `v' 0 ≥ v' 1 ≥ v' 2 ≥ 0`,
together with an injective map `φ` on integer offsets preserving `box3`, squared norm,
and dot product. -/
lemma exists_signed_perm_normalize (v : Fin 3 → ℝ) (hv : ∀ i, |v i| ≤ 1 / 2) :
    ∃ (v' : Fin 3 → ℝ) (φ : (Fin 3 → ℤ) → (Fin 3 → ℤ)),
      (0 ≤ v' 2 ∧ v' 2 ≤ v' 1 ∧ v' 1 ≤ v' 0 ∧ v' 0 ≤ 1 / 2) ∧
      (∑ i : Fin 3, (v' i) ^ 2 = ∑ i : Fin 3, (v i) ^ 2) ∧
      Function.Injective φ ∧
      (∀ a, a ∈ box3 → φ a ∈ box3) ∧
      (∀ a, ∑ i : Fin 3, (φ a i) ^ 2 = ∑ i : Fin 3, (a i) ^ 2) ∧
      (∀ a, ∑ i : Fin 3, (φ a i : ℝ) * v' i = ∑ i : Fin 3, (a i : ℝ) * v i) := by
  obtain ⟨f, hf21, hf10⟩ := exists_perm_abs_antitone v
  let s : Fin 3 → ℤ := fun i => if 0 ≤ v (f i) then 1 else -1
  let v' : Fin 3 → ℝ := fun i => |v (f i)|
  let φ : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun a i => s i * a (f i)
  have hs_sq : ∀ i, s i ^ 2 = 1 := fun i => by
    dsimp [s]; split_ifs <;> norm_num
  have hs_mul : ∀ i, (s i : ℝ) * v (f i) = v' i := fun i => by
    dsimp [s, v']
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  refine ⟨v', φ, ⟨abs_nonneg _, hf21, hf10, hv (f 0)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- `∑ (v' i)^2 = ∑ (v i)^2`
    simpa [v', sq_abs] using Equiv.sum_comp f (fun j => (v j) ^ 2)
  · -- `Function.Injective φ`
    intro a b hab
    ext j
    have h := congr_fun hab (f.symm j)
    dsimp [φ] at h
    rw [Equiv.apply_symm_apply] at h
    have hs_ne : s (f.symm j) ≠ 0 := by dsimp [s]; split_ifs <;> norm_num
    exact mul_left_cancel₀ hs_ne h
  · -- `a ∈ box3 → φ a ∈ box3`
    intro a ha
    rw [mem_box3_iff] at ha ⊢
    intro i
    dsimp [φ, s]
    split_ifs <;> rcases ha (f i) with h | h | h <;> simp [h]
  · -- `∑ (φ a i)^2 = ∑ (a i)^2`
    intro a
    calc ∑ i : Fin 3, (φ a i) ^ 2
        = ∑ i : Fin 3, (a (f i)) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [φ]; rw [mul_pow, hs_sq i, one_mul]
      _ = ∑ i : Fin 3, (a i) ^ 2 := Equiv.sum_comp f (fun j => (a j) ^ 2)
  · -- `∑ (φ a i : ℝ) * v' i = ∑ (a i : ℝ) * v i`
    intro a
    calc ∑ i : Fin 3, (φ a i : ℝ) * v' i
        = ∑ i : Fin 3, (a (f i) : ℝ) * v (f i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [φ]
          rw [← hs_mul i]
          push_cast
          have hsqR : (s i : ℝ) ^ 2 = 1 := by exact_mod_cast hs_sq i
          linear_combination (a (f i) : ℝ) * v (f i) * hsqR
      _ = ∑ i : Fin 3, (a i : ℝ) * v i := Equiv.sum_comp f (fun j => (a j : ℝ) * v j)

/-- Four candidate offsets cannot all occur if their linear conditions conflict. -/
lemma cover {α : Type} [DecidableEq α] (T : Finset α) (a b c d : α) (A B C D : Prop)
    (bad : A → B → C → D → False)
    (covering : ∀ v ∈ T, v = a ∧ A ∨ v = b ∧ B ∨ v = c ∧ C ∨ v = d ∧ D) :
    T.card ≤ 3 := by
  by_cases ha : A
  · by_cases hb : B
    · by_cases hc : C
      · have hd : ¬ D := bad ha hb hc
        apply le_trans _ (Finset.card_le_three (a := a) (b := b) (c := c))
        apply Finset.card_le_card
        intro v hv
        simpa [ha, hb, hc, hd] using covering v hv
      · apply le_trans _ (Finset.card_le_three (a := a) (b := b) (c := d))
        apply Finset.card_le_card
        intro v hv
        have h := covering v hv
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
    · apply le_trans _ (Finset.card_le_three (a := a) (b := c) (c := d))
      apply Finset.card_le_card
      intro v hv
      have h := covering v hv
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  · apply le_trans _ (Finset.card_le_three (a := b) (b := c) (c := d))
    apply Finset.card_le_card
    intro v hv
    have h := covering v hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

abbrev Vec := Fin 3 → ℤ

lemma eq_vec (u : Vec) : u = ![u 0, u 1, u 2] := by
  funext i
  fin_cases i <;> rfl

def hit (x y z t : ℝ) (u : Vec) : Prop :=
  (u 0 : ℝ)*x + (u 1 : ℝ)*y + (u 2 : ℝ)*z =
    t + ((u 0 : ℝ)^2 + (u 1 : ℝ)^2 + (u 2 : ℝ)^2) / 2 - 1

set_option maxHeartbeats 1000000 in
lemma sorted_even {x y z t : ℝ} (hz : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x)
    (ht : 0 < t) (hlt : t < x) (hsmall : t < 1 / 2)
    (T : Finset Vec) (hT : ∀ u ∈ T, u ∈ box3 ∧ Even (∑ i, u i) ∧ hit x y z t u) :
    T.card ≤ 3 := by
  apply cover T ![1,-1,0] ![1,0,-1] ![0,1,1] ![0,1,-1]
    (x-y=t) (x-z=t) (y+z=t) (y-z=t)
  · intros
    linarith
  intro u hu
  obtain ⟨hb, he, hd⟩ := hT u hu
  have hv := eq_vec u
  rw [mem_box3_iff] at hb
  rw [Fin.sum_univ_three] at he
  unfold hit at hd
  rcases hb 0 with h₀ | h₀ | h₀ <;> rcases hb 1 with h₁ | h₁ | h₁ <;>
    rcases hb 2 with h₂ | h₂ | h₂ <;>
    rw [h₀, h₁, h₂] at he <;> first | (exfalso; revert he; decide) | skip
  all_goals
    rw [h₀, h₁, h₂] at hd hv
    norm_num at hd
    first | linarith | left; exact ⟨hv, by linarith⟩
          | right; left; exact ⟨hv, by linarith⟩
          | right; right; left; exact ⟨hv, by linarith⟩
          | right; right; right; exact ⟨hv, by linarith⟩

/- In the other parity there are three negative axial offsets and only
two possible corners. Two corners require the third coordinate to vanish. -/
set_option maxHeartbeats 1000000 in
lemma sorted_odd {x y z t : ℝ} (hz : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x)
    (hx' : x ≤ 1 / 2) (ht : 0 ≤ t) (hsmall : t < 1 / 2)
    (hsq : x^2 + y^2 + z^2 = 2*t)
    (T : Finset Vec) (hT : ∀ u ∈ T, u ∈ box3 ∧ ¬ Even (∑ i, u i) ∧ hit x y z t u) :
    T.card ≤ 3 := by
  have pool : ∀ u ∈ T,
      u = ![-1,0,0] ∧ x+t=1/2 ∨ u = ![0,-1,0] ∧ y+t=1/2 ∨ u = ![0,0,-1] ∧ z+t=1/2 ∨
      u = ![1,1,1] ∧ x+y+z=t+1/2 ∨ u = ![1,1,-1] ∧ x+y-z=t+1/2 := by
    intro u hu
    obtain ⟨hb, he, hd⟩ := hT u hu
    have hv := eq_vec u
    rw [mem_box3_iff] at hb
    rw [Fin.sum_univ_three] at he
    unfold hit at hd
    rcases hb 0 with h₀ | h₀ | h₀ <;> rcases hb 1 with h₁ | h₁ | h₁ <;>
      rcases hb 2 with h₂ | h₂ | h₂ <;>
      rw [h₀, h₁, h₂] at he <;> first | (exfalso; revert he; decide) | skip
    all_goals
      rw [h₀, h₁, h₂] at hd hv
      norm_num at hd
      first | left; exact ⟨hv, by linarith⟩
            | right; left; exact ⟨hv, by linarith⟩
            | right; right; left; exact ⟨hv, by linarith⟩
            | right; right; right; left; exact ⟨hv, by linarith⟩
            | right; right; right; right; exact ⟨hv, by linarith⟩
            | nlinarith only [hd,hz,hy,hx,hx',ht,hsmall,hsq,sq_nonneg z,sq_nonneg y,sq_nonneg x]
  by_cases h0 : z = 0
  · apply cover T ![-1,0,0] ![0,-1,0] ![1,1,1] ![1,1,-1]
      (x+t=1/2) (y+t=1/2) (x+y+z=t+1/2) (x+y-z=t+1/2)
    · intro hx1 hy1 hp _
      have x3 : x = 1/3 := by linarith
      have y3 : y = 1/3 := by linarith
      rw [x3,y3,h0] at hsq
      linarith
    intro u hu
    have h := pool u hu
    have hne : z+t ≠ 1/2 := by linarith
    simpa only [hne, and_false, false_or, or_false] using h
  · have bad : x+t=1/2 → y+t=1/2 → z+t=1/2 →
        (x+y+z=t+1/2 ∨ x+y-z=t+1/2) → False := by
      intro h1 h2 h3 hv
      have ex : y = x := by linarith
      have ez : z = x := by linarith
      rw [ex, ez] at hsq
      rcases hv with hp | hm
      · have x4 : x = 1/4 := by linarith
        rw [x4] at hsq
        linarith
      · have x2 : x = 1/2 := by linarith
        rw [x2] at hsq
        linarith
    by_cases hp : x+y+z=t+1/2
    · apply cover T ![-1,0,0] ![0,-1,0] ![0,0,-1] ![1,1,1]
        (x+t=1/2) (y+t=1/2) (z+t=1/2) (x+y+z=t+1/2)
        (fun a b c e => bad a b c (.inl e))
      intro u hu
      have hn : x+y-z ≠ t+1/2 := by intro h; apply h0; linarith
      simpa only [hn, and_false, false_or, or_false] using pool u hu
    · apply cover T ![-1,0,0] ![0,-1,0] ![0,0,-1] ![1,1,-1]
        (x+t=1/2) (y+t=1/2) (z+t=1/2) (x+y-z=t+1/2)
        (fun a b c e => bad a b c (.inr e))
      intro u hu
      simpa only [hp, and_false, false_or, or_false] using pool u hu

lemma parity {a : Vec} (ha : a ∈ box3) :
    Even (∑ i, a i) ↔ Even (∑ i, a i ^ 2) := by
  rw [mem_box3_iff] at ha
  simp only [Fin.sum_univ_three]
  rcases ha 0 with h0 | h0 | h0 <;>
  rcases ha 1 with h1 | h1 | h1 <;>
  rcases ha 2 with h2 | h2 | h2 <;>
  rw [h0,h1,h2] <;> decide

lemma sorted_card (v : Fin 3 → ℝ) (hv : ∀ i, |v i| ≤ 1 / 2)
    (u : Vec) (hn : Even (u 0 + u 1 + u 2) → ∃ i, v i ≠ 0)
    (A : Finset Vec) (hA : ∀ a ∈ A, a ∈ box3 ∧
      Even ((u 0 + a 0) + (u 1 + a 1) + (u 2 + a 2)) ∧
      ∑ i : Fin 3, (v i - (a i : ℝ)) ^ 2 = 2) : A.card ≤ 3 := by
  obtain ⟨w, f, ⟨hz, hy, hx, hx'⟩, hw, hi, hb, hsq, hdot⟩ :=
    exists_signed_perm_normalize v hv
  let t := (∑ i, v i ^ 2) / 2
  have hnorm : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 2*t := by
    rw [← Fin.sum_univ_three (fun i => (w i)^2), hw]
    unfold t
    ring
  have h0 : 0 ≤ t := by unfold t; positivity
  have lim : 2*t ≤ 3/2 * w 0 := by
    have aux (a : ℝ) (ha : 0 ≤ a) (hl : a ≤ w 0) : a ^ 2 ≤ 1/2 * w 0 := by
      nlinarith [mul_le_mul_of_nonneg_left (hl.trans hx') ha]
    linarith [aux _ ((hz.trans hy).trans hx) le_rfl, aux _ (hz.trans hy) hx,
      aux _ hz (hy.trans hx)]
  have small : t < 1/2 := by linarith
  have hT : ∀ a ∈ A.image f, a ∈ box3 ∧
      (Even (∑ i, a i) ↔ Even (u 0 + u 1 + u 2)) ∧ hit (w 0) (w 1) (w 2) t a := by
    intro a ha
    obtain ⟨b,hbA,rfl⟩ := mem_image.mp ha
    obtain ⟨hbox,he,hd⟩ := hA b hbA
    refine ⟨hb b hbox, ?_, ?_⟩
    · rw [parity (hb b hbox), hsq, ← parity hbox, Fin.sum_univ_three]
      rw [show (u 0 + b 0) + (u 1 + b 1) + (u 2 + b 2) =
        u 0 + u 1 + u 2 + (b 0 + b 1 + b 2) by ring] at he
      exact (Int.even_add.mp he).symm
    · have h := (contact_eq_iff v b).mp hd
      have he : (∑ i, (f b i : ℝ)^2) = ∑ i, (b i : ℝ)^2 := by exact_mod_cast hsq b
      rw [← hdot b, ← he] at h
      unfold hit t
      simp only [Fin.sum_univ_three] at h ⊢
      linarith
  rw [← card_image_of_injective A hi]
  by_cases hu : Even (u 0 + u 1 + u 2)
  · obtain ⟨i, hne⟩ := hn hu
    have tp : 0 < t := by
      have H := (sq_pos_of_ne_zero hne).trans_le
        (single_le_sum (s := univ) (f := fun j => (v j)^2) (fun j _ => sq_nonneg _) (mem_univ i))
      exact half_pos H
    apply sorted_even hz hy hx tp (by linarith : t < w 0) small
    intro a ha
    obtain ⟨h,e,p⟩ := hT a ha
    exact ⟨h,e.mpr hu,p⟩
  · apply sorted_odd hz hy hx hx' h0 small hnorm
    intro a ha
    obtain ⟨h,e,p⟩ := hT a ha
    exact ⟨h,mt e.mp hu,p⟩

end H3Proof

theorem OMA.solution : OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1.H3 := by
  classical
  unfold OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1.H3
  dsimp only
  intro x hx
  -- Round `√2 * x` to the nearest integer vector `u` and set `v = √2 * x - u`.
  let u : Fin 3 → ℤ := fun i => round (Real.sqrt 2 * x i)
  let v : Fin 3 → ℝ := fun i => Real.sqrt 2 * x i - (u i : ℝ)
  have hv : ∀ i : Fin 3, |v i| ≤ 1 / 2 := fun i => abs_sub_round (Real.sqrt 2 * x i)
  -- Finite set of all valid integer offsets `a ∈ box3`.
  let A : Finset (Fin 3 → ℤ) :=
    H3Proof.box3.filter (fun a =>
      Even ((u 0 + a 0) + (u 1 + a 1) + (u 2 + a 2)) ∧
      ∑ i : Fin 3, (v i - (a i : ℝ)) ^ 2 = 2)
  let S : Finset (Fin 3 → ℝ) :=
    A.image (fun a i => ((u i + a i : ℤ) : ℝ) / Real.sqrt 2)
  refine ⟨S, ?_, ?_⟩
  · -- Show `S.card ≤ 3` by showing `A.card ≤ 3`.
    refine Finset.card_image_le.trans ?_
    apply H3Proof.sorted_card v hv u _ A (fun _ h => mem_filter.mp h)
    intro hu_even
    by_contra hall
    push Not at hall
    apply hx
    refine ⟨u, hu_even, fun i => ?_⟩
    have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hi : Real.sqrt 2 * x i = (u i : ℝ) := sub_eq_zero.mp (hall i)
    rw [eq_div_iff hsq, mul_comm, hi]
  · -- Show every `y ∈ F` with `sqDist x y = 1` lies in `S`.
    rintro y ⟨z, hz_even, hy⟩ hsq
    let a : Fin 3 → ℤ := fun i => z i - u i
    have hza : ∀ i, u i + a i = z i := fun i => by simp [a]
    have hy' : y = fun i => ((u i + a i : ℤ) : ℝ) / Real.sqrt 2 := by
      ext i; rw [hy i, hza i]
    rw [hy'] at hsq ⊢
    have hdist : ∑ i : Fin 3, (v i - (a i : ℝ)) ^ 2 = 2 :=
      (H3Proof.scaled_sqDist_eq x u a v (fun _ => rfl)).mp hsq
    have habox : a ∈ H3Proof.box3 := H3Proof.mem_box3_of_contact v hv a hdist
    have hev : Even ((u 0 + a 0) + (u 1 + a 1) + (u 2 + a 2)) := by
      simpa only [hza] using hz_even
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨habox, hev, hdist⟩)
