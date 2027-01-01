import OMAReductions.R_mo_121967_R1

-- Reduction mo-121967.R1.H1.R1 of step mo-121967.R1.H1
-- Credit: @qixingyiguan

namespace OMA.R_mo_121967_R1_H1_R1

open Filter Topology

/-- Finite assignments need not be coherent, let alone continuous.
A single subsequence yields compatible pointwise limits at every index. -/
theorem limitAssignment {X : Type} [MetricSpace X] [CompactSpace X]
    (s : ℕ → X) (f : X → ℝ) (hf : Continuous f) (l u : ℝ → ℝ)
    (h : ∀ n : ℕ, ∃ a : ℕ → ℕ,
      (∀ i < n, |f (s (a i))| ≤ 1 / ((n : ℝ) + 1)) ∧
      ∀ i < n, ∀ j < n, l (dist (s i) (s j)) ≤ dist (s (a i)) (s (a j)) ∧
        dist (s (a i)) (s (a j)) ≤ u (dist (s i) (s j))) :
    ∃ t : ℕ → X, (∀ i, f (t i) = 0) ∧
      ∀ i j, l (dist (s i) (s j)) ≤ dist (t i) (t j) ∧
        dist (t i) (t j) ≤ u (dist (s i) (s j)) := by
  choose a ha hb using h
  let z : ℕ → ℕ → X := fun n i => s (a n i)
  obtain ⟨t,φ,hφ,ht⟩ := SeqCompactSpace.tendsto_subseq z
  have cv (i : ℕ) : Tendsto (fun n => z (φ n) i) atTop (𝓝 (t i)) :=
    tendsto_pi_nhds.mp ht i
  have grow := hφ.tendsto_atTop
  refine ⟨t,?_,?_⟩
  · intro i
    have lim := (hf.continuousAt.tendsto.comp (cv i)).abs
    have err := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp grow
    apply abs_nonpos_iff.mp
    apply le_of_tendsto_of_tendsto lim err
    exact (grow.eventually (eventually_gt_atTop i)).mono fun n hni => ha (φ n) i hni
  intro i j
  have both := (grow.eventually (eventually_gt_atTop i)).and
    (grow.eventually (eventually_gt_atTop j))
  have lim := (cv i).dist (cv j)
  exact ⟨ge_of_tendsto lim (both.mono fun n hn => (hb _ i hn.1 j hn.2).1),
    le_of_tendsto lim (both.mono fun n hn => (hb _ i hn.1 j hn.2).2)⟩

/-- Realize finite prefixes using just a dense list of sample points.
The two distortion controls are independent of the prefix length. -/
def H1 : Prop :=
  ∃ (X : Type) (_ : MetricSpace X), Nontrivial X ∧ CompactSpace X ∧
    ∃ s : ℕ → X, DenseRange s ∧
    ∀ f : X → ℝ, LipschitzWith 2 f → (∃ x, f x < 0) → (∃ x, 0 < f x) →
      ∃ l u : ℝ → ℝ, Continuous l ∧ Continuous u ∧ u 0 = 0 ∧
        (∀ d > 0, 0 < l d) ∧ ∀ n : ℕ, ∃ a : ℕ → ℕ,
        (∀ i < n, |f (s (a i))| ≤ 1 / ((n : ℝ) + 1)) ∧
        ∀ i < n, ∀ j < n, l (dist (s i) (s j)) ≤ dist (s (a i)) (s (a j)) ∧
          dist (s (a i)) (s (a j)) ≤ u (dist (s i) (s j))

/-- Extend controlled data on a dense sequence. Repeated sample points
are allowed because the upper bound vanishes at zero. -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (s t : ℕ → X), DenseRange s →
    ∀ l u : ℝ → ℝ, Continuous l → Continuous u → u 0 = 0 → (∀ d > 0, 0 < l d) →
    (∀ i j, l (dist (s i) (s j)) ≤ dist (t i) (t j) ∧
      dist (t i) (t j) ≤ u (dist (s i) (s j))) →
    ∃ g : C(X, X), Function.Injective g ∧ ∀ i, g (s i) = t i

theorem main : H1 → H2 → OMA.R_mo_121967_R1.H1 := by
  rintro ⟨X,m,nt,cp,s,hs,h⟩ ext
  let _ := m
  let _ := cp
  refine ⟨X,m,TopologicalSpace.SeparableSpace.of_denseRange s hs,nt,cp,?_⟩
  intro f hf hn hp
  obtain ⟨l,u,hl,hu,hu0,hpos,ha⟩ := h f hf hn hp
  obtain ⟨t,ht,hd⟩ := limitAssignment s f hf.continuous l u ha
  obtain ⟨g,hg,hst⟩ := ext X s t hs l u hl hu hu0 hpos hd
  have hz : f ∘ g = (fun _ => (0 : ℝ)) := by
    apply hs.equalizer (hf.continuous.comp g.continuous) continuous_const
    funext i
    change f (g (s i)) = 0
    rw [hst, ht]
  refine ⟨{g}, ?_, ?_, ?_⟩
  · exact equicontinuous_finite.mpr (fun a => a.val.continuous)
  · intro x y hne
    refine ⟨dist (g x) (g y), dist_pos.mpr (hg.ne hne), ?_⟩
    rintro _ rfl
    exact le_rfl
  · intro ε hε
    refine ⟨g,Set.mem_singleton _,fun x => ?_⟩
    have he : f (g x) = 0 := congrFun hz x
    simpa [he] using hε.le

end OMA.R_mo_121967_R1_H1_R1
