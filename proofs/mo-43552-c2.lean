import OMAStatements.S_mo_43552_c2

open OMA.S_mo_43552_c2 Filter Topology
namespace TorusProof

lemma rn (x y : ℝ) : 0 ≤ radial x y := Real.sqrt_nonneg _
lemma rs (x y : ℝ) : radial x y ^ 2 = x^2 + y^2 :=
  Real.sq_sqrt (by positivity)

lemma coords (x y : ℝ) : |x| ≤ radial x y ∧ |y| ≤ radial x y := by
  have h := rn x y
  constructor <;> rw [← sq_le_sq₀ (abs_nonneg _) h, sq_abs, rs] <;>
    nlinarith [sq_nonneg x, sq_nonneg y]

lemma stepRad (x y a b : ℝ) : radial x y - radial a b ≤ |x-a| + |y-b| := by
  obtain ⟨ha,hb⟩ := coords a b
  have h (u v s : ℝ) (hv : |v| ≤ s) :
      u^2 ≤ v^2 + 2*s*|u-v| + |u-v|^2 := by
    have hu := abs_sub_abs_le_abs_sub u v
    have ht := (sq_le_sq₀ (abs_nonneg u) (show 0 ≤ |v| + |u-v| by positivity)).2
      (by linarith)
    nlinarith [sq_abs u, sq_abs v, mul_le_mul_of_nonneg_right hv (abs_nonneg (u-v))]
  have h0 := rn a b
  rw [sub_le_iff_le_add, ← sq_le_sq₀ (rn x y) (by positivity), rs]
  nlinarith [h x a _ ha, h y b _ hb, rs a b,
    mul_nonneg (abs_nonneg (x-a)) (abs_nonneg (y-b))]

lemma radLip (x y a b : ℝ) : |radial x y - radial a b| ≤ |x-a| + |y-b| := by
  have h := stepRad a b x y
  rw [abs_sub_comm a, abs_sub_comm b] at h
  exact abs_le.mpr ⟨by linarith, stepRad x y a b⟩

lemma lip (R : ℝ) (p d : Vec) (c t : ℝ) :
    |tube R (atParam p d c) - tube R (atParam p d t)| ≤ size d * |t-c| := by
  unfold tube
  refine (radLip _ _ _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  refine (add_le_add (radLip _ _ _ _) (le_refl _)).trans ?_
  have e (x v : ℝ) : |x+c*v-(x+t*v)| = |v| *|t-c| := by
    rw [abs_sub_comm, show x+t*v-(x+c*v) = v*(t-c) by ring, abs_mul]
  simp only [atParam, size, e, add_mul, le_refl]

lemma testEq (R r : ℝ) (q : Vec) (w : ℝ) (hR : 0 < R) (hr : 0 < r) (hw : 0 ≤ w) :
    shell R r q w = true ↔ |tube R q - r| ≤ w := by
  let a := radial q.x q.y
  let b := q.x^2 + q.y^2 + R^2 + q.z^2
  let k := 2*R*a
  have ha : 0 ≤ a := rn _ _
  have hk : 0 ≤ k := by unfold k; positivity
  have he : 4*R^2*(q.x^2 + q.y^2) = k^2 := by
    change 4*R^2*(q.x^2 + q.y^2) = (2*R*radial q.x q.y)^2
    rw [mul_pow, rs]; ring
  have ht : 0 ≤ tube R q := rn _ _
  have hs : tube R q ^ 2 = b - k := by
    unfold tube b k a
    rw [rs]
    nlinarith [rs q.x q.y]
  have up (u : ℝ) : (u ≤ 0 ∨ u^2 ≤ k^2) ↔ u ≤ k := by
    by_cases hu : u ≤ 0
    · exact iff_of_true (.inl hu) (hu.trans hk)
    rw [or_iff_right hu, sq_le_sq₀ (le_of_not_ge hu) hk]
  have lo (l : ℝ) : (0 ≤ l ∧ k^2 ≤ l^2) ↔ k ≤ l := by
    constructor
    · exact fun h => (sq_le_sq₀ hk h.1).1 h.2
    · exact fun h => ⟨hk.trans h, (sq_le_sq₀ hk (hk.trans h)).2 h⟩
  simp only [shell, decide_eq_true_eq, he, up, lo]
  change (b - (r+w)^2 ≤ k ∧ (r ≤ w ∨ k ≤ b - (r-w)^2)) ↔ _
  have h1 := sq_le_sq₀ ht (show 0 ≤ r+w by positivity)
  rw [abs_le]
  by_cases h : r ≤ w
  · have hh0 : r ≤ w ∨ k ≤ b - (r-w)^2 := .inl h
    constructor
    · intro hh
      exact ⟨by linarith, by linarith [h1.mp (by linarith [hh.1] : tube R q ^ 2 ≤ (r+w)^2)]⟩
    · intro hh
      exact ⟨by linarith [h1.mpr (by linarith [hh.2])], hh0⟩
  rw [or_iff_right h]
  have h2 := sq_le_sq₀ (show 0 ≤ r-w by linarith) ht
  constructor
  · rintro ⟨hu,hl⟩
    exact ⟨by linarith [h2.mp (by linarith)], by linarith [h1.mp (by linarith)]⟩
  · rintro ⟨hl,hu⟩
    exact ⟨by linarith [h1.mpr (by linarith)], by linarith [h2.mpr (by linarith)]⟩

lemma cover (f : ℝ → ℝ → Bool) (t : ℝ)
    (safe : ∀ c h, |t-c| ≤ h → f c h = true) (n : ℕ) (c h : ℝ)
    (ht : |t-c| ≤ h) : ∃ x ∈ (scan f n c h).1, |t-x| ≤ h / 2^n := by
  induction n generalizing c h with
  | zero => exact ⟨c, by simp [scan, safe c h ht], by simpa using ht⟩
  | succ n ih =>
    simp only [scan, safe c h ht, if_true, List.mem_append]
    rw [pow_succ', ← div_div]
    obtain ⟨hu,hv⟩ := abs_le.mp ht
    rcases le_total t c with htc|htc
    · obtain ⟨x,hx,he⟩ := ih (c-h/2) (h/2) (abs_le.mpr ⟨by linarith, by linarith⟩)
      exact ⟨x,.inl hx,he⟩
    · obtain ⟨x,hx,he⟩ := ih (c+h/2) (h/2) (abs_le.mpr ⟨by linarith, by linarith⟩)
      exact ⟨x,.inr hx,he⟩

lemma keep (f : ℝ → ℝ → Bool) (n : ℕ) (c h x : ℝ) (hh : 0 ≤ h)
    (hx : x ∈ (scan f n c h).1) : |x-c| ≤ h ∧ f x (h / 2^n) = true := by
  induction n generalizing c h with
  | zero =>
    by_cases e : f c h = true
    · simp [scan, e] at hx
      subst x
      simp [hh, e]
    · simp [scan, e] at hx
  | succ n ih =>
    by_cases e : f c h = true
    · simp only [scan, e, if_true, List.mem_append] at hx
      rw [pow_succ', ← div_div]
      rcases hx with hx|hx
      · obtain ⟨hb,hf⟩ := ih _ _ (by positivity) hx
        obtain ⟨hu,hv⟩ := abs_le.mp hb
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,hf⟩
      · obtain ⟨hb,hf⟩ := ih _ _ (by positivity) hx
        obtain ⟨hu,hv⟩ := abs_le.mp hb
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,hf⟩
    · simp [scan,e] at hx

lemma cost (f : ℝ → ℝ → Bool) (n : ℕ) (c h : ℝ) :
    (scan f (n+1) c h).2 = (scan f n c h).2 + 2 * (scan f n c h).1.length ∧
    (scan f n c h).2 < 2^(n+1) := by
  induction n generalizing c h with
  | zero => by_cases e : f c h = true <;> simp [scan,e]
  | succ n ih =>
    have a := ih (c-h/2) (h/2)
    have b := ih (c+h/2) (h/2)
    by_cases e : f c h = true
    · have eq (m : ℕ) : scan f (m+1) c h =
          ((scan f m (c-h/2) (h/2)).1 ++ (scan f m (c+h/2) (h/2)).1,
          1 + (scan f m (c-h/2) (h/2)).2 + (scan f m (c+h/2) (h/2)).2) := by
        rw [scan, if_pos e]
      rw [eq (n+1), eq n]
      simp only [List.length_append]
      rw [pow_succ 2 (n+1)]
      constructor <;> omega
    · simp [scan,e]

lemma bounded (R r : ℝ) (p d : Vec) (hr : 0 < r) (hR : r < R)
    (hd : 0 < size d) (t : ℝ) (ht : tube R (atParam p d t) = r) :
    |t| ≤ bound R r p d := by
  let q := atParam p d t
  obtain ⟨ha,hz⟩ := coords (radial q.x q.y - R) q.z
  change radial (radial q.x q.y - R) q.z = r at ht
  rw [ht] at ha hz
  obtain ⟨hx,hy⟩ := coords q.x q.y
  have he (x v : ℝ) : |t| * |v| ≤ |x| + |x+t*v| := by
    rw [← abs_mul]
    simpa [sub_neg_eq_add, add_comm] using abs_sub_le (t*v) (-x) 0
  rw [bound, le_div_iff₀ hd, size, size, mul_add, mul_add]
  have h1 : |t| * |d.x| ≤ |p.x| + |q.x| := he _ _
  have h2 : |t| * |d.y| ≤ |p.y| + |q.y| := he _ _
  have h3 : |t| * |d.z| ≤ |p.z| + |q.z| := he _ _
  linarith [(abs_le.mp ha).2]

lemma cluster (f : ℝ → ℝ) (hf : Continuous f) (a b v B : ℝ)
    (L : ℕ → List ℝ) (hs : ∀ n, ∀ c ∈ L n, c ∈ Set.Icc a b ∧ |f c| ≤ v * (B / 2^n))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ c ∈ L n, ∃ t ∈ Set.Icc a b, f t = 0 ∧ |t-c| < ε := by
  let bad := {c : ℝ | ∀ t : ℝ, t ∈ Set.Icc a b → f t = 0 → ε ≤ |t-c|}
  have hc : IsClosed bad := by
    unfold bad
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  suffices ∃ N : ℕ, ∀ n ≥ N, ∀ c ∈ L n, c ∉ bad by
    simpa only [bad, Set.mem_ofPred_eq, not_forall, exists_prop, not_le] using this
  by_cases hn : (Set.Icc a b ∩ bad).Nonempty
  · obtain ⟨x,hx,hm⟩ := (isCompact_Icc.inter_right hc).exists_isMinOn hn hf.abs.continuousOn
    have hp : 0 < |f x| := abs_pos.mpr (fun he => by
      have h := hx.2 x hx.1 he
      simp [hε.not_ge] at h)
    have ht : Tendsto (fun n : ℕ => v * (B / 2^n)) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
      simpa only [inv_pow, div_eq_mul_inv, mul_zero] using (h.const_mul B).const_mul v
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hp))
    exact ⟨N, fun n hn' c hc' hb =>
      (not_lt_of_ge (hm (show c ∈ Set.Icc a b ∩ bad from ⟨(hs n c hc').1,hb⟩)))
        (lt_of_le_of_lt (hs n c hc').2 (hN n hn'))⟩
  exact ⟨0, fun n _ c hc' hb => hn ⟨c,(hs n c hc').1,hb⟩⟩

end TorusProof

open TorusProof

theorem OMA.solution : type_of% @OMA.S_mo_43552_c2.main := by
  intro R r hr hR p d hd ray
  let B := bound R r p d
  let m : ℝ := if ray then B else 0
  let f := fun c h => shell R r (atParam p d c) (size d * h)
  let g := fun t => tube R (atParam p d t) - r
  have hR' := hr.trans hR
  have hB : 0 < B := by
    have hp : 0 ≤ size p := by unfold size; positivity
    unfold B bound
    positivity
  have forward (x : ℝ) (hx : x ∈ Set.Icc (m-B) (m+B)) : ray = true → 0 ≤ x := by
    intro e
    have hm : m = B := if_pos e
    linarith [hx.1]
  have survive (n : ℕ) (c : ℝ) (hc : c ∈ (scan f n m B).1) :
      c ∈ Set.Icc (m-B) (m+B) ∧ |g c| ≤ size d * (B / 2^n) := by
    obtain ⟨hb,ht⟩ := keep f n m B c hB.le hc
    obtain ⟨hu,hv⟩ := abs_le.mp hb
    exact ⟨⟨by linarith,by linarith⟩,
      (testEq R r _ _ hR' hr (by positivity : 0 ≤ size d * (B / 2^n))).mp ht⟩
  constructor
  · intro n
    refine ⟨?_, ?_, cost f n m B⟩
    · rintro t ⟨ht,he⟩
      refine cover f t ?safe n m B ?start
      case start =>
        obtain ⟨hu,hv⟩ := abs_le.mp (show |t| ≤ B from bounded R r p d hr hR hd t he)
        unfold m
        split
        · rename_i e
          exact abs_le.mpr ⟨by linarith [ht e],by linarith⟩
        · exact abs_le.mpr ⟨by linarith,by linarith⟩
      case safe =>
        intro c h hh
        have hw := (abs_nonneg _).trans hh
        apply (testEq R r _ _ hR' hr (mul_nonneg hd.le hw)).mpr
        rw [← he]
        exact (lip R p d c t).trans (mul_le_mul_of_nonneg_left hh hd.le)
    · intro c hc
      exact ⟨forward c (survive n c hc).1, (survive n c hc).2⟩
  · intro ε hε
    have hg : Continuous g := by unfold g tube atParam radial; fun_prop
    obtain ⟨N,hN⟩ := cluster g hg (m-B) (m+B) (size d) B
      (fun n => (scan f n m B).1) survive ε hε
    refine ⟨N, ?_⟩
    intro n hn c hc
    obtain ⟨t,ht,he,hc'⟩ := hN n hn c hc
    exact ⟨t, ⟨forward t ht, sub_eq_zero.mp he⟩, hc'⟩

