import OMAStatements.S_mo_484326_c2

open OMA.S_mo_484326_c2

namespace SewingProof

variable {T : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem edge_small (g : C(Edge T, V)) :
    g ∈ L₁ T V ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (s t : Point T) (hst : s ≤ t), t.val - s.val ≤ δ →
        ‖g ⟨(s, t), hst⟩‖ ≤ ε * (t.val - s.val) := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, h⟩ := h ε hε
    refine ⟨δ, hδ, fun s t hst hd => ?_⟩
    have hb := h ⟨(s, t), hst⟩ hd
    rw [abs_of_nonneg (show 0 ≤ span₁ (T := T) ⟨(s, t), hst⟩ from sub_nonneg.mpr hst)] at hb
    exact hb
  · intro h ε hε
    obtain ⟨δ, hδ, h⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    rintro ⟨⟨s, t⟩, hst⟩ hd
    exact (h s t hst hd).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hε.le)

/-- 两条短边的跨度之和等于长边跨度，因而小量对上边界算子封闭。 -/
private theorem small_boundary (r : C(Edge T, V)) (hr : r ∈ L₁ T V) :
    d₁ T V r ∈ L₂ T V := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := (edge_small r).mp hr (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨⟨s, u, t⟩, hsu, hut⟩ hd
  change t.val - s.val ≤ δ at hd
  have h₁ : s.val ≤ u.val := hsu
  have h₂ : u.val ≤ t.val := hut
  change ‖r ⟨(s, t), hsu.trans hut⟩ - r ⟨(s, u), hsu⟩ - r ⟨(u, t), hut⟩‖ ≤
    ε * |t.val - s.val|
  rw [abs_of_nonneg (sub_nonneg.mpr (h₁.trans h₂))]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (h s t (hsu.trans hut) hd)
      (h s u hsu (by linarith)))) (h u t hut (by linarith))).trans_eq ?_)
  ring

/-- 将可以拼接的局部估计沿有限分割延拓到整个区间。 -/
private theorem subdivide (P : Point T → Point T → Prop)
    (join : ∀ s u t, P s u → P u t → P s t)
    {δ : ℝ} (hδ : 0 < δ)
    (short : ∀ s t : Point T, s ≤ t → t.val - s.val ≤ δ → P s t)
    (s t : Point T) (hst : s ≤ t) : P s t := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((t.val - s.val) / δ)
  have hlen := ((div_lt_iff₀ hδ).mp hn).le
  clear hn
  induction n generalizing s with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hlen
    exact short s t hst (hlen.trans hδ.le)
  | succ n ih =>
    by_cases h : t.val - s.val ≤ δ
    · exact short s t hst h
    have hut : s.val + δ ≤ t.val := by linarith
    let u : Point T := ⟨s.val + δ, add_nonneg s.property.1 hδ.le, hut.trans t.property.2⟩
    refine join s u t (short s u (show s.val ≤ s.val + δ by linarith)
      (show s.val + δ - s.val ≤ δ by linarith)) (ih u hut ?_)
    rw [Nat.cast_succ, add_mul, one_mul] at hlen
    change t.val - (s.val + δ) ≤ _
    linarith

private theorem constant_of_small (f : C(Point T, V)) (hf : d₀ T V f ∈ L₁ T V)
    (s t : Point T) (hst : s ≤ t) : f t = f s := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add ?_) (norm_nonneg _)
  intro ε hε
  have hT : 0 < T + 1 := by linarith [t.property.1, t.property.2]
  let c := ε / (T + 1)
  have hc : 0 < c := div_pos hε hT
  obtain ⟨δ, hδ, h⟩ := (edge_small _).mp hf c hc
  have bound : ‖f t - f s‖ ≤ c * (t.val - s.val) := by
    refine subdivide (fun a b : Point T => ‖f b - f a‖ ≤ c * (b.val - a.val))
      ?_ hδ h s t hst
    intro a b d hab hbd
    rw [← sub_add_sub_cancel (f d) (f b) (f a)]
    exact (norm_add_le _ _).trans ((add_le_add hbd hab).trans_eq (by ring))
  calc
    _ ≤ c * (T + 1) := bound.trans (mul_le_mul_of_nonneg_left
      (by linarith [s.property.1, t.property.2]) hc.le)
    _ = 0 + ε := by rw [zero_add, div_mul_cancel₀ _ hT.ne']

private theorem range_iff (hT : 0 ≤ T) (g : C(Edge T, V)) :
    (L₁ T V).mkQ g ∈ LinearMap.range (D₀ T V) ↔ ∃! f, Sews T V hT g f := by
  let z : Point T := ⟨0, le_rfl, hT⟩
  constructor
  · rintro ⟨f, hf⟩
    let F := f - ContinuousMap.const (Point T) (f z)
    have hF : Sews T V hT g F := by
      have hd : d₀ T V F = d₀ T V f := by
        ext p
        change (f p.val.2 - f z) - (f p.val.1 - f z) = f p.val.2 - f p.val.1
        abel
      refine ⟨sub_self (f z), ?_⟩
      rw [hd]
      exact (Submodule.Quotient.eq _).mp hf.symm
    refine ⟨F, hF, ?_⟩
    intro k hk
    have hdiff : d₀ T V (k - F) ∈ L₁ T V := by
      rw [map_sub, show d₀ T V k - d₀ T V F =
        (g - d₀ T V F) - (g - d₀ T V k) by abel]
      exact (L₁ T V).sub_mem hF.2 hk.2
    ext t
    have ht := constant_of_small _ hdiff z t t.property.1
    change k t - F t = k ⟨0, le_rfl, hT⟩ - F ⟨0, le_rfl, hT⟩ at ht
    rw [hk.1, hF.1, sub_self] at ht
    exact sub_eq_zero.mp ht
  · rintro ⟨f, hf, _⟩
    exact ⟨f, ((Submodule.Quotient.eq _).mpr hf.2).symm⟩

private theorem cohomology_iff (D : Q₁ T V →ₗ[ℝ] Q₂ T V)
    (hD : D.comp (D₀ T V) = 0) :
    Subsingleton (HOne T V D) ↔ ∀ x, D x = 0 ↔ x ∈ LinearMap.range (D₀ T V) := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  constructor
  · intro h x
    constructor
    · intro hx
      exact h (show (⟨x, hx⟩ : LinearMap.ker D) ∈ (⊤ : Submodule ℝ (LinearMap.ker D))
        from trivial)
    · rintro ⟨f, rfl⟩
      exact DFunLike.congr_fun hD f
  · intro h x _
    exact (h x.val).mp x.property

private theorem interpretation (hT : 0 ≤ T) (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] :
    ∃ D : Q₁ T V →ₗ[ℝ] Q₂ T V,
      (∀ g, D ((L₁ T V).mkQ g) = (L₂ T V).mkQ (d₁ T V g)) ∧
      D.comp (D₀ T V) = 0 ∧
      (∀ g, (L₁ T V).mkQ g ∈ LinearMap.range (D₀ T V) ↔ ∃! f, Sews T V hT g f) ∧
      (Subsingleton (HOne T V D) ↔
        ∀ g, d₁ T V g ∈ L₂ T V ↔ ∃! f, Sews T V hT g f) := by
  let D := (L₁ T V).mapQ (L₂ T V) (d₁ T V) (fun {r} hr => small_boundary r hr)
  have desc (g) : D ((L₁ T V).mkQ g) = (L₂ T V).mkQ (d₁ T V g) := rfl
  have sq : D.comp (D₀ T V) = 0 := by
    apply LinearMap.ext
    intro f
    have h : d₁ T V (d₀ T V f) = 0 := by
      ext p
      change f p.val.2.2 - f p.val.1 - (f p.val.2.1 - f p.val.1) -
        (f p.val.2.2 - f p.val.2.1) = 0
      abel
    change D ((L₁ T V).mkQ (d₀ T V f)) = 0
    rw [desc, h, map_zero]
  refine ⟨D, desc, sq, range_iff hT, ?_⟩
  have closed (g) : D ((L₁ T V).mkQ g) = 0 ↔ d₁ T V g ∈ L₂ T V := by
    rw [desc]
    exact Submodule.Quotient.mk_eq_zero _
  rw [cohomology_iff D sq]
  constructor
  · intro h g
    exact (closed g).symm.trans ((h _).trans (range_iff hT g))
  · intro h x
    obtain ⟨g, rfl⟩ := (L₁ T V).mkQ_surjective x
    exact (closed g).trans ((h g).trans (range_iff hT g).symm)

/- 在临界指数上，斜率随尺度趋于无穷，但一次细分造成的相对误差趋于零。 -/

private noncomputable def slope (x : ℝ) := Real.sqrt (-Real.log x)
private noncomputable def profile (x : ℝ) := x * slope x

private noncomputable def obstacle : C(Edge 1, ℝ) :=
  ⟨fun p => profile (span₁ p), by
    have hc : Continuous (@span₁ 1) := by unfold span₁; fun_prop
    have he : (fun p : Edge 1 => profile (span₁ p)) =
        fun p => Real.sqrt (-(span₁ p * Real.log (span₁ p)) * span₁ p) := by
      funext p
      have hp : 0 ≤ span₁ p := sub_nonneg.mpr p.property
      rw [show -(span₁ p * Real.log (span₁ p)) * span₁ p =
        (span₁ p)^2 * (-Real.log (span₁ p)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp]
      rfl
    rw [he]
    exact ((Real.continuous_mul_log.comp hc).neg.mul hc).sqrt⟩

private theorem large_slope {x M : ℝ} (hM : 0 < M) (hx : 0 < x)
    (h : x ≤ Real.exp (-(M ^ 2))) : M ≤ slope x := by
  have hl := Real.log_le_log hx h
  rw [Real.log_exp] at hl
  exact (Real.sqrt_sq hM.le).symm.le.trans (Real.sqrt_le_sqrt (by linarith))

/-- 比较子区间的增量与按整个区间的斜率计算的增量。
关键估计是 x log(h/x) ≤ h，对 0 < x ≤ h 一致成立。 -/
private theorem deviation {c x h : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hxh : x ≤ h)
    (hcut : h ≤ Real.exp (-((1 / c) ^ 2))) :
    0 ≤ profile x - x * slope h ∧ profile x - x * slope h ≤ c * h := by
  rcases hx.eq_or_lt with he | hx
  · subst x
    simpa [profile] using mul_nonneg hc.le hxh
  have hh : 0 < h := hx.trans_le hxh
  have hlog := Real.log_le_log hh hcut
  rw [Real.log_exp] at hlog
  have hhlog : 0 ≤ -Real.log h := by linarith [sq_nonneg (1 / c)]
  have hxl := neg_le_neg (Real.log_le_log hx hxh)
  have hs : slope h ≤ slope x := Real.sqrt_le_sqrt hxl
  have hd : 0 ≤ profile x - x * slope h :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left hs hx.le)
  refine ⟨hd, ?_⟩
  have bound : (profile x - x * slope h) * (slope x + slope h) ≤ h := by
    calc
      _ = x * (slope x ^ 2 - slope h ^ 2) := by unfold profile; ring
      _ = x * Real.log (h / x) := by
        unfold slope
        rw [Real.sq_sqrt (hhlog.trans hxl), Real.sq_sqrt hhlog,
          Real.log_div hh.ne' hx.ne']
        ring
      _ ≤ x * (h / x - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hh hx)) hx.le
      _ ≤ h := by rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one]; linarith
  have hs' : 1 / c ≤ slope x + slope h :=
    (large_slope (one_div_pos.mpr hc) hh hcut).trans
      (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hb := (mul_le_mul_of_nonneg_left hs' hd).trans bound
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hc, mul_comm h] at hb
  exact hb

private theorem obstacle_closed : d₁ 1 ℝ obstacle ∈ L₂ 1 ℝ := by
  intro ε hε
  refine ⟨Real.exp (-((1 / (ε / 2)) ^ 2)), Real.exp_pos _, ?_⟩
  rintro ⟨⟨s, u, t⟩, hsu, hut⟩ hd
  let x := u.val - s.val
  let y := t.val - u.val
  let h := t.val - s.val
  have hx : 0 ≤ x := sub_nonneg.mpr hsu
  have hy : 0 ≤ y := sub_nonneg.mpr hut
  have hsum : x + y = h := by unfold x y h; ring
  change h ≤ _ at hd
  obtain ⟨hx₁, hx₂⟩ := deviation (half_pos hε) hx (show x ≤ h by linarith) hd
  obtain ⟨hy₁, hy₂⟩ := deviation (half_pos hε) hy (show y ≤ h by linarith) hd
  have hh : 0 ≤ h := hsum ▸ add_nonneg hx hy
  have hscale : profile h = x * slope h + y * slope h := by
    rw [← add_mul, hsum]; rfl
  change ‖profile h - profile x - profile y‖ ≤ ε * |h|
  rw [Real.norm_eq_abs, abs_of_nonneg hh, abs_le]
  constructor
  · linarith only [hscale, hx₂, hy₂]
  · linarith only [hscale, hx₁, hy₁, mul_nonneg hε.le hh]

/-- 若存在原函数，则每个足够短的区间上的割线斜率都比指定常数大。
拼接后同样的下界适用于整个单位区间，导致矛盾。 -/
private theorem obstacle_not_sewn (f : C(Point 1, ℝ)) :
    obstacle - d₀ 1 ℝ f ∉ L₁ 1 ℝ := by
  intro hf
  obtain ⟨δ, hδ, hb⟩ := (edge_small _).mp hf 1 one_pos
  let z : Point 1 := ⟨0, le_rfl, zero_le_one⟩
  let o : Point 1 := ⟨1, zero_le_one, le_rfl⟩
  let M := |f o - f z| + 2
  have hM : 0 < M := by unfold M; positivity
  have bound : (M - 1) * (o.val - z.val) ≤ f o - f z := by
    refine subdivide (fun a b : Point 1 => (M - 1) * (b.val - a.val) ≤ f b - f a)
      ?_ (lt_min hδ (Real.exp_pos (-(M ^ 2)))) ?_ z o zero_le_one
    · intro a b d hab hbd
      linarith
    · intro a b hab hlen
      obtain ⟨ha, hcut⟩ := le_min_iff.mp hlen
      have h := hb a b hab ha
      change ‖profile (b.val - a.val) - (f b - f a)‖ ≤ 1 * (b.val - a.val) at h
      rw [Real.norm_eq_abs, one_mul] at h
      have hlow : (b.val - a.val) * M ≤ profile (b.val - a.val) := by
        unfold profile
        rcases (show 0 ≤ b.val - a.val from sub_nonneg.mpr hab).eq_or_lt with he | hp
        · rw [← he, zero_mul, zero_mul]
        exact mul_le_mul_of_nonneg_left (large_slope hM hp hcut) hp.le
      linarith only [hlow, (abs_le.mp h).2]
  change (|f o - f z| + 2 - 1) * (1 - 0) ≤ f o - f z at bound
  linarith [le_abs_self (f o - f z)]

end SewingProof

open SewingProof

theorem OMA.solution : type_of% @OMA.S_mo_484326_c2.main := by
  refine ⟨?_, obstacle, obstacle_closed, obstacle_not_sewn⟩
  intro T hT V _ _
  exact ⟨small_boundary, interpretation hT V⟩
