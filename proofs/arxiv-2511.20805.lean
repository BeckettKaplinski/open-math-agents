import OMAStatements.S_arxiv_2511_20805
import Mathlib

noncomputable section
open scoped BigOperators



namespace M3Tropical

def LocalSlope (f : ℝ → ℝ) (x : ℝ) (forward : Bool) (m : ℤ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℝ,
    0 ≤ (if forward then y - x else x - y) →
    (if forward then y - x else x - y) < ε →
    f y = f x + (m : ℝ) * (if forward then y - x else x - y)

def LocalSlope.const (c x : ℝ) (forward : Bool) :
    LocalSlope (fun _ => c) x forward 0 := by
  refine ⟨1, by norm_num, ?_⟩
  intro y h₀ h₁
  simp

def LocalSlope.add {f g : ℝ → ℝ} {x : ℝ} {forward : Bool} {m n : ℤ}
    (hf : LocalSlope f x forward m) (hg : LocalSlope g x forward n) :
    LocalSlope (fun y => f y + g y) x forward (m + n) := by
  obtain ⟨ε, hε, hf⟩ := hf
  obtain ⟨δ, hδ, hg⟩ := hg
  refine ⟨min ε δ, lt_min hε hδ, ?_⟩
  intro y h₀ h₁
  dsimp only
  rw [hf y h₀ (lt_of_lt_of_le h₁ (min_le_left _ _)),
    hg y h₀ (lt_of_lt_of_le h₁ (min_le_right _ _))]
  push_cast
  ring

def LocalSlope.int_mul {f : ℝ → ℝ} {x : ℝ} {forward : Bool} {m : ℤ}
    (hf : LocalSlope f x forward m) (a : ℤ) :
    LocalSlope (fun y => (a : ℝ) * f y) x forward (a * m) := by
  obtain ⟨ε, hε, hf⟩ := hf
  refine ⟨ε, hε, ?_⟩
  intro y h₀ h₁
  dsimp only
  rw [hf y h₀ h₁]
  push_cast
  ring

def LocalSlope.finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (m : ι → ℤ) (x : ℝ) (forward : Bool)
    (h : ∀ i ∈ s, LocalSlope (f i) x forward (m i)) :
    LocalSlope (fun y => ∑ i ∈ s, f i y) x forward (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LocalSlope.const 0 x forward
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

def hinge (a x : ℝ) : ℝ := max 0 (x - a)

def hinge_right (a x : ℝ) :
    LocalSlope (hinge a) x true (if a ≤ x then 1 else 0) := by
  by_cases h : a ≤ x
  · refine ⟨1, by norm_num, ?_⟩
    intro y h₀ h₁
    simp only [↓reduceIte] at h₀ h₁ ⊢
    have hy : a ≤ y := by linarith
    simp only [hinge, max_eq_right (sub_nonneg.mpr hy),
      max_eq_right (sub_nonneg.mpr h), if_pos h, Int.cast_one]
    ring
  · refine ⟨a - x, sub_pos.mpr (lt_of_not_ge h), ?_⟩
    intro y h₀ h₁
    simp only [↓reduceIte] at h₀ h₁ ⊢
    have hy : y ≤ a := by linarith
    have hx : x ≤ a := le_of_lt (lt_of_not_ge h)
    simp [hinge, max_eq_left (sub_nonpos.mpr hy),
      max_eq_left (sub_nonpos.mpr hx), h]

def hinge_left (a x : ℝ) :
    LocalSlope (hinge a) x false (if a < x then -1 else 0) := by
  by_cases h : a < x
  · refine ⟨x - a, sub_pos.mpr h, ?_⟩
    intro y h₀ h₁
    simp only [Bool.false_eq_true, ↓reduceIte] at h₀ h₁ ⊢
    have hy : a ≤ y := by linarith
    simp only [hinge, max_eq_right (sub_nonneg.mpr hy),
      max_eq_right (sub_nonneg.mpr h.le), if_pos h, Int.cast_neg, Int.cast_one]
    ring
  · refine ⟨1, by norm_num, ?_⟩
    intro y h₀ h₁
    simp only [Bool.false_eq_true, ↓reduceIte] at h₀ h₁ ⊢
    have hx : x ≤ a := le_of_not_gt h
    have hy : y ≤ a := by linarith
    simp [hinge, max_eq_left (sub_nonpos.mpr hy),
      max_eq_left (sub_nonpos.mpr hx), h]

end M3Tropical


namespace M3Tropical

structure MetricData (n m : ℕ) where
  src : Fin m → Fin n
  dst : Fin m → Fin n
  length : Fin m → ℝ
  length_pos : ∀ e, 0 < length e

abbrev MetricPoint (n m : ℕ) := Fin n ⊕ (Fin m × Set.Ioo (0 : ℝ) 1)

def metricPointOn {n m : ℕ} (G : MetricData n m) (e : Fin m)
    (t : Set.Icc (0 : ℝ) 1) : MetricPoint n m :=
  if ht : t.val ∈ Set.Ioo (0 : ℝ) 1 then Sum.inr (e, ⟨t.val, ht⟩)
  else Sum.inl (if t.val = 0 then G.src e else G.dst e)

def directionAvailable (t : Set.Icc (0 : ℝ) 1) (forward : Bool) : Prop :=
  if forward then t.val < 1 else 0 < t.val

def paramDistance (s t : ℝ) (forward : Bool) : ℝ :=
  if forward then t - s else s - t

def MetricSlope {n m : ℕ} (G : MetricData n m)
    (f : MetricPoint n m → ℝ) (p : MetricPoint n m)
    (e : Fin m) (forward : Bool) (slope : ℤ) : Prop :=
  (¬ (∃ t, metricPointOn G e t = p ∧ directionAvailable t forward) ∧ slope = 0) ∨
    ∃ t, metricPointOn G e t = p ∧ directionAvailable t forward ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : Set.Icc (0 : ℝ) 1,
        0 ≤ paramDistance t.val q.val forward →
        paramDistance t.val q.val forward < ε →
          f (metricPointOn G e q) =
            f p + (slope : ℝ) * G.length e * paramDistance t.val q.val forward

def MetricPrincipal {n m : ℕ} (G : MetricData n m)
    (D : MetricPoint n m →₀ ℤ) : Prop :=
  ∃ f : MetricPoint n m → ℝ, ∀ p : MetricPoint n m,
    ∃ slopes : Fin m × Bool → ℤ,
      (∀ direction, MetricSlope G f p direction.1 direction.2 (slopes direction)) ∧
        D p = ∑ direction, slopes direction

def glue {n m : ℕ} (G : MetricData n m) (fV : Fin n → ℝ)
    (fE : Fin m → ℝ → ℝ) : MetricPoint n m → ℝ :=
  Sum.elim fV (fun p => fE p.1 (p.2.val * G.length p.1))

def glue_pointOn {n m : ℕ} (G : MetricData n m)
    (fV : Fin n → ℝ) (fE : Fin m → ℝ → ℝ)
    (hstart : ∀ e, fE e 0 = fV (G.src e))
    (hend : ∀ e, fE e (G.length e) = fV (G.dst e))
    (e : Fin m) (t : Set.Icc (0 : ℝ) 1) :
    glue G fV fE (metricPointOn G e t) = fE e (t.val * G.length e) := by
  unfold metricPointOn
  split_ifs with ht hzero
  · rfl
  · simp [glue, hzero, hstart]
  · have hone : t.val = 1 := by
      rcases t.property with ⟨ht₀, ht₁⟩
      simp only [Set.mem_Ioo, not_and_or, not_lt] at ht
      rcases ht with ht | ht
      · exact False.elim (hzero (le_antisymm ht ht₀))
      · exact le_antisymm ht₁ ht
    simp [glue, hone, hend]

def MetricSlope.of_local {n m : ℕ} (G : MetricData n m)
    (fV : Fin n → ℝ) (fE : Fin m → ℝ → ℝ)
    (hstart : ∀ e, fE e 0 = fV (G.src e))
    (hend : ∀ e, fE e (G.length e) = fV (G.dst e))
    (e : Fin m) (t : Set.Icc (0 : ℝ) 1) (forward : Bool) (slope : ℤ)
    (hdir : directionAvailable t forward)
    (hlocal : LocalSlope (fE e) (t.val * G.length e) forward slope) :
    MetricSlope G (glue G fV fE) (metricPointOn G e t) e forward slope := by
  obtain ⟨ε, hε, hlocal⟩ := hlocal
  refine Or.inr ⟨t, rfl, hdir, ε / G.length e,
    div_pos hε (G.length_pos e), ?_⟩
  intro q h₀ h₁
  have hdist : (if forward then q.val * G.length e - t.val * G.length e
      else t.val * G.length e - q.val * G.length e) =
      paramDistance t.val q.val forward * G.length e := by
    cases forward <;> simp [paramDistance] <;> ring
  have hnonneg : 0 ≤ paramDistance t.val q.val forward * G.length e :=
    mul_nonneg h₀ (G.length_pos e).le
  have hsmall : paramDistance t.val q.val forward * G.length e < ε :=
    (lt_div_iff₀ (G.length_pos e)).mp h₁
  have hh := hlocal (q.val * G.length e)
    (by simpa only [hdist] using hnonneg) (by simpa only [hdist] using hsmall)
  rw [glue_pointOn G fV fE hstart hend e q,
    glue_pointOn G fV fE hstart hend e t]
  rw [hdist] at hh
  nlinarith [hh]

def MetricPrincipal.neg {n m : ℕ} {G : MetricData n m}
    {D : MetricPoint n m →₀ ℤ} (h : MetricPrincipal G D) :
    MetricPrincipal G (-D) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun p => -f p, ?_⟩
  intro p
  obtain ⟨s, hs, hsum⟩ := hf p
  refine ⟨fun d => -s d, ?_, ?_⟩
  · intro d
    rcases hs d with hnone | ⟨t, ht, hdir, ε, hε, hlocal⟩
    · exact Or.inl ⟨hnone.1, by dsimp only; rw [hnone.2]; simp⟩
    · refine Or.inr ⟨t, ht, hdir, ε, hε, ?_⟩
      intro q h₀ h₁
      dsimp only
      rw [hlocal q h₀ h₁]
      push_cast
      ring
  · simpa only [Finsupp.neg_apply, Finset.sum_neg_distrib] using congrArg Neg.neg hsum

end M3Tropical


namespace M3Tropical

def metricPointOn_zero {n m : ℕ} (G : MetricData n m) (e : Fin m) :
    metricPointOn G e ⟨0, by constructor <;> norm_num⟩ = Sum.inl (G.src e) := by
  simp [metricPointOn]

def metricPointOn_one {n m : ℕ} (G : MetricData n m) (e : Fin m) :
    metricPointOn G e ⟨1, by constructor <;> norm_num⟩ = Sum.inl (G.dst e) := by
  simp [metricPointOn]

def pointOn_eq_vertex {n m : ℕ} (G : MetricData n m) (e : Fin m)
    (t : Set.Icc (0 : ℝ) 1) (v : Fin n) :
    metricPointOn G e t = Sum.inl v ↔
      (t.val = 0 ∧ G.src e = v) ∨ (t.val = 1 ∧ G.dst e = v) := by
  unfold metricPointOn
  split_ifs with ht hz
  · have h₀ : t.val ≠ 0 := ne_of_gt ht.1
    have h₁ : t.val ≠ 1 := ne_of_lt ht.2
    simp [h₀, h₁]
  · simp [hz]
  · have hone : t.val = 1 := by
      rcases t.property with ⟨ht₀, ht₁⟩
      simp only [Set.mem_Ioo, not_and_or, not_lt] at ht
      rcases ht with ht | ht
      · exact False.elim (hz (le_antisymm ht ht₀))
      · exact le_antisymm ht₁ ht
    simp [hone]

def pointOn_eq_interior {n m : ℕ} (G : MetricData n m) (e : Fin m)
    (t : Set.Icc (0 : ℝ) 1) (q : Fin m × Set.Ioo (0 : ℝ) 1) :
    metricPointOn G e t = Sum.inr q ↔ e = q.1 ∧ t.val = q.2.val := by
  unfold metricPointOn
  split_ifs with ht
  · rcases q with ⟨e₀, t₀⟩
    rcases t₀ with ⟨t₀, ht₀⟩
    simp only [Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq]
  · constructor
    · intro h
      cases h
    · rintro ⟨he, hv⟩
      exact False.elim (ht (by rw [hv]; exact q.2.property))

def MetricSlope.vertex_right {n m : ℕ} (G : MetricData n m)
    (fV : Fin n → ℝ) (fE : Fin m → ℝ → ℝ)
    (hstart : ∀ e, fE e 0 = fV (G.src e))
    (hend : ∀ e, fE e (G.length e) = fV (G.dst e))
    (e : Fin m) (v : Fin n) (s : ℤ)
    (hlocal : LocalSlope (fE e) 0 true s) :
    MetricSlope G (glue G fV fE) (Sum.inl v) e true
      (if v = G.src e then s else 0) := by
  by_cases hv : v = G.src e
  · subst v
    have h := MetricSlope.of_local G fV fE hstart hend e
      ⟨0, by constructor <;> norm_num⟩ true s (by norm_num [directionAvailable])
      (by simpa using hlocal)
    simpa [metricPointOn, glue] using h
  · apply Or.inl
    refine ⟨?_, by simp [hv]⟩
    rintro ⟨t, ht, hdir⟩
    rcases (pointOn_eq_vertex G e t v).mp ht with ⟨hz, hs⟩ | ⟨ho, hs⟩
    · exact hv hs.symm
    · simp [directionAvailable, ho] at hdir

def MetricSlope.vertex_left {n m : ℕ} (G : MetricData n m)
    (fV : Fin n → ℝ) (fE : Fin m → ℝ → ℝ)
    (hstart : ∀ e, fE e 0 = fV (G.src e))
    (hend : ∀ e, fE e (G.length e) = fV (G.dst e))
    (e : Fin m) (v : Fin n) (s : ℤ)
    (hlocal : LocalSlope (fE e) (G.length e) false s) :
    MetricSlope G (glue G fV fE) (Sum.inl v) e false
      (if v = G.dst e then s else 0) := by
  by_cases hv : v = G.dst e
  · subst v
    have h := MetricSlope.of_local G fV fE hstart hend e
      ⟨1, by constructor <;> norm_num⟩ false s (by norm_num [directionAvailable])
      (by simpa using hlocal)
    simpa [metricPointOn, glue] using h
  · apply Or.inl
    refine ⟨?_, by simp [hv]⟩
    rintro ⟨t, ht, hdir⟩
    rcases (pointOn_eq_vertex G e t v).mp ht with ⟨hz, hs⟩ | ⟨ho, hs⟩
    · simp [directionAvailable, hz] at hdir
    · exact hv hs.symm

def MetricSlope.interior_here {n m : ℕ} (G : MetricData n m)
    (fV : Fin n → ℝ) (fE : Fin m → ℝ → ℝ)
    (hstart : ∀ e, fE e 0 = fV (G.src e))
    (hend : ∀ e, fE e (G.length e) = fV (G.dst e))
    (e : Fin m) (t : Set.Ioo (0 : ℝ) 1) (forward : Bool) (s : ℤ)
    (hlocal : LocalSlope (fE e) (t.val * G.length e) forward s) :
    MetricSlope G (glue G fV fE) (Sum.inr (e, t)) e forward s := by
  have h := MetricSlope.of_local G fV fE hstart hend e
    ⟨t.val, ⟨t.property.1.le, t.property.2.le⟩⟩ forward s
    (by cases forward
        · simpa [directionAvailable] using t.property.1
        · simpa [directionAvailable] using t.property.2) hlocal
  simpa [metricPointOn, t.property] using h

def MetricSlope.interior_elsewhere {n m : ℕ} (G : MetricData n m)
    (f : MetricPoint n m → ℝ) (e e₀ : Fin m) (t : Set.Ioo (0 : ℝ) 1)
    (forward : Bool) (he : e ≠ e₀) :
    MetricSlope G f (Sum.inr (e₀, t)) e forward 0 := by
  apply Or.inl
  refine ⟨?_, rfl⟩
  rintro ⟨q, hq, hdir⟩
  exact he ((pointOn_eq_interior G e q (e₀, t)).mp hq).1

def metricCutPoint {n m : ℕ} (G : MetricData n m) (e : Fin m)
    (a : Set.Icc (0 : ℝ) (G.length e)) : MetricPoint n m :=
  metricPointOn G e
    ⟨a.val / G.length e,
      ⟨div_nonneg a.property.1 (G.length_pos e).le,
        (div_le_one (G.length_pos e)).mpr a.property.2⟩⟩

def hingeDirection {n m : ℕ} (G : MetricData n m) (e : Fin m)
    (a : Set.Icc (0 : ℝ) (G.length e)) (w : ℤ)
    (p : MetricPoint n m) (forward : Bool) : ℤ :=
  match p with
  | Sum.inl v =>
      if forward then
        if v = G.src e ∧ a.val = 0 then w else 0
      else
        if v = G.dst e ∧ a.val < G.length e then -w else 0
  | Sum.inr q =>
      if e = q.1 then
        if forward then (if a.val ≤ q.2.val * G.length e then w else 0)
        else (if a.val < q.2.val * G.length e then -w else 0)
      else 0

def hingeDivisor {n m : ℕ} (G : MetricData n m) (e : Fin m)
    (a : Set.Icc (0 : ℝ) (G.length e)) (w : ℤ) : MetricPoint n m →₀ ℤ :=
  Finsupp.single (metricCutPoint G e a) w - Finsupp.single (Sum.inl (G.dst e)) w

def metricCutPoint_eq_vertex {n m : ℕ} (G : MetricData n m)
    (e : Fin m) (a : Set.Icc (0 : ℝ) (G.length e)) (v : Fin n) :
    metricCutPoint G e a = Sum.inl v ↔
      (a.val = 0 ∧ G.src e = v) ∨
      (a.val = G.length e ∧ G.dst e = v) := by
  rw [metricCutPoint, pointOn_eq_vertex]
  have hne := ne_of_gt (G.length_pos e)
  simp only [div_eq_zero_iff, hne, or_false, div_eq_one_iff_eq hne]

def metricCutPoint_eq_interior {n m : ℕ} (G : MetricData n m)
    (e : Fin m) (a : Set.Icc (0 : ℝ) (G.length e))
    (q : Fin m × Set.Ioo (0 : ℝ) 1) :
    metricCutPoint G e a = Sum.inr q ↔
      e = q.1 ∧ a.val = q.2.val * G.length e := by
  rw [metricCutPoint, pointOn_eq_interior]
  rw [div_eq_iff (ne_of_gt (G.length_pos e))]

end M3Tropical


namespace M3Tropical

def hingeDirection_add {n m : ℕ} (G : MetricData n m)
    (e : Fin m) (a : Set.Icc (0 : ℝ) (G.length e)) (w : ℤ)
    (p : MetricPoint n m) :
    hingeDirection G e a w p false + hingeDirection G e a w p true =
      hingeDivisor G e a w p := by
  classical
  rcases p with v | ⟨e₀, t⟩
  · by_cases ha₀ : a.val = 0
    · have hp : metricCutPoint G e a = Sum.inl (G.src e) :=
        (metricCutPoint_eq_vertex G e a (G.src e)).mpr (Or.inl ⟨ha₀, rfl⟩)
      by_cases hs : v = G.src e <;> by_cases hd : v = G.dst e <;>
        simp [hingeDirection, hingeDivisor, Finsupp.single_apply, hp, ha₀,
          G.length_pos e, hs, hd, eq_comm] <;> split_ifs <;> abel
    · by_cases ha₁ : a.val = G.length e
      · have hp : metricCutPoint G e a = Sum.inl (G.dst e) :=
          (metricCutPoint_eq_vertex G e a (G.dst e)).mpr (Or.inr ⟨ha₁, rfl⟩)
        simp [hingeDirection, hingeDivisor, hp, ha₁, ne_of_gt (G.length_pos e)]
      · have hlt : a.val < G.length e := lt_of_le_of_ne a.property.2 ha₁
        have hp : metricCutPoint G e a ≠ Sum.inl v := by
          intro hp
          rcases (metricCutPoint_eq_vertex G e a v).mp hp with h | h
          · exact ha₀ h.1
          · exact ha₁ h.1
        by_cases hd : v = G.dst e
        · have hp' : metricCutPoint G e a ≠ Sum.inl (G.dst e) := by
            simpa only [hd] using hp
          simp [hingeDirection, hingeDivisor, Finsupp.single_apply, hp', ha₀, hlt, hd, eq_comm]
        · simp [hingeDirection, hingeDivisor, Finsupp.single_apply, hp, ha₀, hlt, hd, eq_comm]
  · by_cases he : e = e₀
    · subst e
      have hp : metricCutPoint G e₀ a = Sum.inr (e₀, t) ↔
          a.val = t.val * G.length e₀ := by
        simpa using metricCutPoint_eq_interior G e₀ a (e₀, t)
      rcases lt_trichotomy a.val (t.val * G.length e₀) with hlt | heq | hgt
      · have hne : metricCutPoint G e₀ a ≠ Sum.inr (e₀, t) := by
          intro h
          exact (ne_of_lt hlt) (hp.mp h)
        simp [hingeDirection, hingeDivisor, Finsupp.single_apply, hne, hlt, hlt.le]
      · have heqp := hp.mpr heq
        simp [hingeDirection, hingeDivisor, Finsupp.single_apply, heqp, heq]
      · have hne : metricCutPoint G e₀ a ≠ Sum.inr (e₀, t) := by
          intro h
          exact (ne_of_gt hgt) (hp.mp h)
        simp [hingeDirection, hingeDivisor, Finsupp.single_apply, hne,
          not_le.mpr hgt, not_lt.mpr hgt.le]
    · have hp : metricCutPoint G e a ≠ Sum.inr (e₀, t) := by
        intro h
        exact he ((metricCutPoint_eq_interior G e a (e₀, t)).mp h).1
      simp [hingeDirection, hingeDivisor, Finsupp.single_apply, hp, he]

def edgeHinges {n m : ℕ} {ι : Fin m → Type*} [∀ e, Fintype (ι e)] (G : MetricData n m)
    (c : Fin m → ℝ)
    (a : (e : Fin m) → ι e → Set.Icc (0 : ℝ) (G.length e))
    (w : (e : Fin m) → ι e → ℤ) (e : Fin m) (x : ℝ) : ℝ :=
  c e + ∑ i, (w e i : ℝ) * hinge (a e i).val x

def edgeHinges_right {n m : ℕ} {ι : Fin m → Type*} [∀ e, Fintype (ι e)] (G : MetricData n m)
    (c : Fin m → ℝ)
    (a : (e : Fin m) → ι e → Set.Icc (0 : ℝ) (G.length e))
    (w : (e : Fin m) → ι e → ℤ) (e : Fin m) (x : ℝ) :
    LocalSlope (edgeHinges G c a w e) x true
      (∑ i, w e i * (if (a e i).val ≤ x then 1 else 0)) := by
  have hs := LocalSlope.finset_sum Finset.univ
    (fun i y => (w e i : ℝ) * hinge (a e i).val y)
    (fun i => w e i * (if (a e i).val ≤ x then 1 else 0)) x true
    (fun i hi => (hinge_right (a e i).val x).int_mul (w e i))
  change LocalSlope (fun y => c e + ∑ i, (w e i : ℝ) * hinge (a e i).val y)
    x true _
  simpa only [zero_add] using (LocalSlope.const (c e) x true).add hs

def edgeHinges_left {n m : ℕ} {ι : Fin m → Type*} [∀ e, Fintype (ι e)] (G : MetricData n m)
    (c : Fin m → ℝ)
    (a : (e : Fin m) → ι e → Set.Icc (0 : ℝ) (G.length e))
    (w : (e : Fin m) → ι e → ℤ) (e : Fin m) (x : ℝ) :
    LocalSlope (edgeHinges G c a w e) x false
      (∑ i, w e i * (if (a e i).val < x then -1 else 0)) := by
  have hs := LocalSlope.finset_sum Finset.univ
    (fun i y => (w e i : ℝ) * hinge (a e i).val y)
    (fun i => w e i * (if (a e i).val < x then -1 else 0)) x false
    (fun i hi => (hinge_left (a e i).val x).int_mul (w e i))
  change LocalSlope (fun y => c e + ∑ i, (w e i : ℝ) * hinge (a e i).val y)
    x false _
  simpa only [zero_add] using (LocalSlope.const (c e) x false).add hs

def edgeHinges_slope {n m : ℕ} {ι : Fin m → Type*} [∀ e, Fintype (ι e)] (G : MetricData n m)
    (fV : Fin n → ℝ) (c : Fin m → ℝ)
    (a : (e : Fin m) → ι e → Set.Icc (0 : ℝ) (G.length e))
    (w : (e : Fin m) → ι e → ℤ)
    (hstart : ∀ e, edgeHinges G c a w e 0 = fV (G.src e))
    (hend : ∀ e, edgeHinges G c a w e (G.length e) = fV (G.dst e))
    (p : MetricPoint n m) (e : Fin m) (forward : Bool) :
    MetricSlope G (glue G fV (edgeHinges G c a w)) p e forward
      (∑ i, hingeDirection G e (a e i) (w e i) p forward) := by
  classical
  rcases p with v | ⟨e₀, t⟩
  · cases forward
    · have h := MetricSlope.vertex_left G fV (edgeHinges G c a w) hstart hend
        e v _ (edgeHinges_left G c a w e (G.length e))
      by_cases hv : v = G.dst e
      · simpa [hingeDirection, hv, mul_ite] using h
      · simpa [hingeDirection, hv] using h
    · have h := MetricSlope.vertex_right G fV (edgeHinges G c a w) hstart hend
        e v _ (edgeHinges_right G c a w e 0)
      have ha : ∀ i, (a e i).val ≤ 0 ↔ (a e i).val = 0 := by
        intro i
        constructor
        · exact fun h => le_antisymm h (a e i).property.1
        · intro h
          rw [h]
      by_cases hv : v = G.src e
      · simpa [hingeDirection, hv, mul_ite, ha] using h
      · simpa [hingeDirection, hv] using h
  · by_cases he : e = e₀
    · subst e
      cases forward
      · have h := MetricSlope.interior_here G fV (edgeHinges G c a w) hstart hend
          e₀ t false _ (edgeHinges_left G c a w e₀ (t.val * G.length e₀))
        simpa [hingeDirection, mul_ite] using h
      · have h := MetricSlope.interior_here G fV (edgeHinges G c a w) hstart hend
          e₀ t true _ (edgeHinges_right G c a w e₀ (t.val * G.length e₀))
        simpa [hingeDirection, mul_ite] using h
    · simpa [hingeDirection, he] using
        MetricSlope.interior_elsewhere G (glue G fV (edgeHinges G c a w)) e e₀ t forward he

def edgeHinges_principal {n m : ℕ} {ι : Fin m → Type*} [∀ e, Fintype (ι e)] (G : MetricData n m)
    (fV : Fin n → ℝ) (c : Fin m → ℝ)
    (a : (e : Fin m) → ι e → Set.Icc (0 : ℝ) (G.length e))
    (w : (e : Fin m) → ι e → ℤ)
    (hstart : ∀ e, edgeHinges G c a w e 0 = fV (G.src e))
    (hend : ∀ e, edgeHinges G c a w e (G.length e) = fV (G.dst e)) :
    MetricPrincipal G (∑ e, ∑ i, hingeDivisor G e (a e i) (w e i)) := by
  classical
  refine ⟨glue G fV (edgeHinges G c a w), ?_⟩
  intro p
  refine ⟨fun d => ∑ i, hingeDirection G d.1 (a d.1 i) (w d.1 i) p d.2,
    fun d => edgeHinges_slope G fV c a w hstart hend p d.1 d.2, ?_⟩
  simp only [Finsupp.finsetSum_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [add_comm, hingeDirection_add]

end M3Tropical


namespace M3Tropical

def MetricPositiveRank {n m : ℕ} (G : MetricData n m)
    (D : MetricPoint n m →₀ ℤ) : Prop :=
  ∀ p : MetricPoint n m, ∃ E : MetricPoint n m →₀ ℤ,
    (∀ q, 0 ≤ E q) ∧ MetricPrincipal G (D - Finsupp.single p 1 - E)

def positiveRank_of_principal_family {n m : ℕ} (G : MetricData n m)
    (D : MetricPoint n m →₀ ℤ)
    (h : ∀ p : MetricPoint n m, ∃ B : MetricPoint n m →₀ ℤ,
      MetricPrincipal G B ∧ (∀ q, 0 ≤ (D + B) q) ∧ 1 ≤ (D + B) p) :
    MetricPositiveRank G D := by
  classical
  intro p
  obtain ⟨B, hB, hnonneg, hp⟩ := h p
  let E : MetricPoint n m →₀ ℤ := D + B - Finsupp.single p 1
  refine ⟨E, ?_, ?_⟩
  · intro q
    by_cases hq : p = q
    · subst q
      simp only [E, Finsupp.sub_apply, Finsupp.single_eq_same]
      linarith
    · simpa [E, Finsupp.single_apply, hq] using hnonneg q
  · have heq : D - Finsupp.single p 1 - E = -B := by
      dsimp only [E]
      abel
    rw [heq]
    exact hB.neg

end M3Tropical


namespace M3Tropical

structure ClipData {X : Type*} {V : Type*} [Fintype V] [DecidableEq V] (node : V → X) (S : Type*) [Fintype S] where
  value : V → ℤ
  low : S → V
  high : S → V
  weight : S → ℤ
  weight_nonneg : ∀ e, 0 ≤ weight e
  weight_eq : ∀ e, weight e = value (high e) - value (low e)
  cut : ℝ → S → X
  cut_node : ∀ e, 0 < weight e → ∀ a v,
    cut a e = node v ↔
      (a ≤ (value (low e) : ℝ) ∧ low e = v) ∨
      ((value (high e) : ℝ) ≤ a ∧ high e = v)

def nodeDivisor {X : Type*} {V : Type*} [Fintype V] [DecidableEq V] (node : V → X) (d : V → ℤ) : X →₀ ℤ :=
  ∑ v, Finsupp.single (node v) (d v)

def ClipData.cutDivisor {X : Type*} {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] {node : V → X}
    (C : ClipData node S) (a : ℝ) : X →₀ ℤ :=
  ∑ e, (Finsupp.single (C.cut a e) (C.weight e) -
    Finsupp.single (node (C.high e)) (C.weight e))

def ClipData.incoming {X : Type*} {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] {node : V → X}
    (C : ClipData node S) (v : V) : ℤ :=
  ∑ e, if C.low e = v then C.weight e else 0

def ClipData.baseDivisor {X : Type*} {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] {node : V → X}
    (C : ClipData node S) (v : V) : ℤ :=
  ∑ e, ((if C.low e = v then C.weight e else 0) -
    (if C.high e = v then C.weight e else 0))

def nodeDivisor_apply_node {X : Type*} {V : Type*} [Fintype V] [DecidableEq V] (node : V → X)
    (hinj : Function.Injective node) (d : V → ℤ) (v : V) :
    nodeDivisor node d (node v) = d v := by
  classical
  simp [nodeDivisor, Finsupp.finsetSum_apply, Finsupp.single_apply, hinj.eq_iff]

def nodeDivisor_apply_off {X : Type*} {V : Type*} [Fintype V] [DecidableEq V] (node : V → X)
    (d : V → ℤ) (p : X) (hp : ∀ v, node v ≠ p) :
    nodeDivisor node d p = 0 := by
  classical
  simp [nodeDivisor, Finsupp.finsetSum_apply, Finsupp.single_apply, hp]

def ClipData.term_apply_node {X : Type*} {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] {node : V → X}
    (hinj : Function.Injective node) (C : ClipData node S)
    (e : S) (a : ℝ) (v : V) :
    (Finsupp.single (C.cut a e) (C.weight e) -
      Finsupp.single (node (C.high e)) (C.weight e)) (node v) =
      if (C.value v : ℝ) < a then 0
      else if a < (C.value v : ℝ) then
        (if C.low e = v then C.weight e else 0) -
          (if C.high e = v then C.weight e else 0)
      else (if C.low e = v then C.weight e else 0) := by
  classical
  by_cases hw : C.weight e = 0
  · simp [hw]
  have hpos : 0 < C.weight e := by have := C.weight_nonneg e; omega
  have hne : C.low e ≠ C.high e := by
    intro h
    have heq := C.weight_eq e
    rw [h, sub_self] at heq
    omega
  by_cases hl : C.low e = v
  · have hh : C.high e ≠ v := fun h => hne (hl.trans h.symm)
    have hcut : C.cut a e = node v ↔ a ≤ (C.value v : ℝ) := by
      simpa [hl, hh] using C.cut_node e hpos a v
    simp only [Finsupp.sub_apply, Finsupp.single_apply, hinj.eq_iff, hcut]
    rcases lt_trichotomy (C.value v : ℝ) a with ha | ha | ha
    · simp [hl, hh, ha, not_le.mpr ha]
    · subst a
      simp [hl, hh]
    · simp [hl, hh, ha, ha.le, not_lt.mpr ha.le]
  · by_cases hh : C.high e = v
    · have hcut : C.cut a e = node v ↔ (C.value v : ℝ) ≤ a := by
        simpa [hl, hh] using C.cut_node e hpos a v
      simp only [Finsupp.sub_apply, Finsupp.single_apply, hinj.eq_iff, hcut]
      rcases lt_trichotomy (C.value v : ℝ) a with ha | ha | ha
      · simp [hl, hh, ha, ha.le]
      · subst a
        simp [hl, hh]
      · simp [hl, hh, ha, not_le.mpr ha, not_lt.mpr ha.le]
    · have hcut : C.cut a e ≠ node v := by
        intro h
        rcases (C.cut_node e hpos a v).mp h with h | h
        · exact hl h.2
        · exact hh h.2
      simp [Finsupp.single_apply, hinj.eq_iff, hcut, hl, hh]

def ClipData.cutDivisor_apply_node {X : Type*} {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    {node : V → X} (hinj : Function.Injective node) (C : ClipData node S)
    (a : ℝ) (v : V) :
    C.cutDivisor a (node v) =
      if (C.value v : ℝ) < a then 0
      else if a < (C.value v : ℝ) then C.baseDivisor v else C.incoming v := by
  classical
  simp only [cutDivisor, Finsupp.finsetSum_apply]
  simp_rw [C.term_apply_node hinj]
  by_cases h₀ : (C.value v : ℝ) < a
  · simp [h₀]
  · by_cases h₁ : a < (C.value v : ℝ)
    · simp [h₀, h₁, baseDivisor]
    · simp [h₀, h₁, incoming]

def ClipData.incoming_nonneg {X : Type*} {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] {node : V → X}
    (C : ClipData node S) (v : V) : 0 ≤ C.incoming v := by
  unfold incoming
  apply Finset.sum_nonneg
  intro e he
  split_ifs
  · exact C.weight_nonneg e
  · exact le_rfl

def ClipData.term_apply_off_nonneg {X : Type*} {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] {node : V → X}
    (C : ClipData node S) (e : S) (a : ℝ) (p : X)
    (hp : ∀ v, node v ≠ p) :
    0 ≤ (Finsupp.single (C.cut a e) (C.weight e) -
      Finsupp.single (node (C.high e)) (C.weight e)) p := by
  classical
  simp only [Finsupp.sub_apply, Finsupp.single_apply, hp, ↓reduceIte, sub_zero]
  split_ifs
  · exact C.weight_nonneg e
  · exact le_rfl

def ClipData.effective_clipping {X : Type*} {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] {node : V → X}
    (hinj : Function.Injective node) (C : ClipData node S) (d : V → ℤ)
    (hd : ∀ v, 0 ≤ d v) (hbase : ∀ v, 0 ≤ d v + C.baseDivisor v)
    (a : ℝ) (p : X) :
    0 ≤ (nodeDivisor node d + C.cutDivisor a) p := by
  classical
  by_cases hp : ∃ v, node v = p
  · obtain ⟨v, rfl⟩ := hp
    simp only [Finsupp.add_apply, nodeDivisor_apply_node node hinj,
      C.cutDivisor_apply_node hinj]
    split_ifs
    · simpa using hd v
    · exact hbase v
    · exact add_nonneg (hd v) (C.incoming_nonneg v)
  · have hoff : ∀ v, node v ≠ p := by simpa using hp
    rw [Finsupp.add_apply, nodeDivisor_apply_off node d p hoff, zero_add]
    simp only [cutDivisor, Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg (fun e he => C.term_apply_off_nonneg e a p hoff)

def ClipData.clipping_hits_node {X : Type*} {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] {node : V → X}
    (hinj : Function.Injective node) (C : ClipData node S)
    (d : V → ℤ) (v : V) (hhit : 1 ≤ d v + C.incoming v) :
    1 ≤ (nodeDivisor node d + C.cutDivisor (C.value v : ℝ)) (node v) := by
  simpa [Finsupp.add_apply, nodeDivisor_apply_node node hinj,
    C.cutDivisor_apply_node hinj] using hhit

def ClipData.clipping_hits_off {X : Type*} {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] {node : V → X}
    (C : ClipData node S) (d : V → ℤ) (p : X)
    (hp : ∀ v, node v ≠ p) (e : S) (a : ℝ)
    (hcut : C.cut a e = p) (hweight : 0 < C.weight e) :
    1 ≤ (nodeDivisor node d + C.cutDivisor a) p := by
  classical
  rw [Finsupp.add_apply, nodeDivisor_apply_off node d p hp, zero_add]
  have heq : (Finsupp.single (C.cut a e) (C.weight e) -
      Finsupp.single (node (C.high e)) (C.weight e)) p = C.weight e := by
    simp [Finsupp.single_apply, hcut, hp]
  have hle := Finset.single_le_sum
    (fun i hi => C.term_apply_off_nonneg i a p hp) (Finset.mem_univ e)
  rw [heq] at hle
  simp only [cutDivisor, Finsupp.finsetSum_apply]
  omega

end M3Tropical


namespace M3Tropical

structure NatMetricData (n m : ℕ) where
  src : Fin m → Fin n
  dst : Fin m → Fin n
  length : Fin m → ℕ
  length_pos : ∀ e, 0 < length e

def NatMetricData.realData {n m : ℕ} (G : NatMetricData n m) : MetricData n m where
  src := G.src
  dst := G.dst
  length := fun e => G.length e
  length_pos := fun e => by exact_mod_cast G.length_pos e


end M3Tropical


namespace M3Tropical

abbrev GridNode {n m : ℕ} (G : NatMetricData n m) :=
  Fin n ⊕ (Σ e : Fin m, Fin (G.length e - 1))

abbrev GridSegment {n m : ℕ} (G : NatMetricData n m) :=
  Σ e : Fin m, Fin (G.length e)

def gridNodePoint {n m : ℕ} (G : NatMetricData n m) :
    GridNode G → MetricPoint n m
  | Sum.inl v => Sum.inl v
  | Sum.inr ⟨e, j⟩ =>
      Sum.inr (e, ⟨((j.val + 1 : ℕ) : ℝ) / (G.length e : ℝ), by
        have hL : 0 < (G.length e : ℝ) := by exact_mod_cast G.length_pos e
        have hj : j.val + 1 < G.length e := by omega
        constructor
        · positivity
        · apply (div_lt_one hL).mpr
          exact_mod_cast hj⟩)

def gridSegmentPoint {n m : ℕ} (G : NatMetricData n m)
    (s : GridSegment G) (t : Set.Icc (0 : ℝ) 1) : MetricPoint n m :=
  metricCutPoint G.realData s.1
    ⟨(s.2.val : ℝ) + t.val, by
      have hj : (s.2.val : ℝ) + 1 ≤ (G.length s.1 : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt s.2.isLt
      exact ⟨add_nonneg (Nat.cast_nonneg _) t.property.1,
        by dsimp [NatMetricData.realData]; linarith [t.property.2]⟩⟩

def gridNodePoint_injective {n m : ℕ} (G : NatMetricData n m) :
    Function.Injective (gridNodePoint G) := by
  intro a b h
  rcases a with a | ⟨e, i⟩
  · rcases b with b | ⟨f, j⟩
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
  · rcases b with b | ⟨f, j⟩
    · cases h
    · have he : e = f := by
        have hh := congrArg (fun p : Fin m × Set.Ioo (0 : ℝ) 1 => p.1)
          (Sum.inr.inj h)
        exact hh
      subst f
      have hv : ((i.val + 1 : ℕ) : ℝ) / (G.length e : ℝ) =
          ((j.val + 1 : ℕ) : ℝ) / (G.length e : ℝ) := by
        exact congrArg (fun p : Fin m × Set.Ioo (0 : ℝ) 1 => p.2.val)
          (Sum.inr.inj h)
      have hL : (G.length e : ℝ) ≠ 0 := by
        exact_mod_cast ne_of_gt (G.length_pos e)
      have hv' : i.val + 1 = j.val + 1 := by
        have hmul := congrArg (fun x : ℝ => x * (G.length e : ℝ)) hv
        simp only [div_mul_cancel₀ _ hL] at hmul
        exact_mod_cast hmul
      have hij : i = j := by apply Fin.ext; omega
      subst j
      rfl

def gridSegment_interior_not_node {n m : ℕ} (G : NatMetricData n m)
    (s : GridSegment G) (t : Set.Ioo (0 : ℝ) 1) (v : GridNode G) :
    gridSegmentPoint G s ⟨t.val, ⟨t.property.1.le, t.property.2.le⟩⟩ ≠
      gridNodePoint G v := by
  intro h
  have hL : 0 < (G.length s.1 : ℝ) := by exact_mod_cast G.length_pos s.1
  have hj : (s.2.val : ℝ) + 1 ≤ (G.length s.1 : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt s.2.isLt
  have h₀ : 0 < (s.2.val : ℝ) + t.val := by
    linarith [(Nat.cast_nonneg s.2.val : (0 : ℝ) ≤ (s.2.val : ℝ)), t.property.1]
  have h₁ : (s.2.val : ℝ) + t.val < (G.length s.1 : ℝ) := by
    linarith [t.property.2]
  rcases v with v | ⟨e, j⟩
  · have hh := (metricCutPoint_eq_vertex G.realData s.1 _ v).mp h
    rcases hh with h | h
    · have hh : (s.2.val : ℝ) + t.val = 0 := h.1
      linarith
    · dsimp [NatMetricData.realData] at h
      linarith
  · have hh := (metricCutPoint_eq_interior G.realData s.1 _
        (e, ⟨((j.val + 1 : ℕ) : ℝ) / (G.length e : ℝ), by
          have hLe : 0 < (G.length e : ℝ) := by exact_mod_cast G.length_pos e
          constructor
          · positivity
          · apply (div_lt_one hLe).mpr
            exact_mod_cast (show j.val + 1 < G.length e by omega)⟩)).mp h
    rcases hh with ⟨he, hv⟩
    cases he
    have hne : (G.length s.1 : ℝ) ≠ 0 := ne_of_gt hL
    simp only [NatMetricData.realData, div_mul_cancel₀ _ hne] at hv
    have hleft : (s.2.val : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by
      linarith [t.property.1]
    have hright : ((j.val + 1 : ℕ) : ℝ) < ((s.2.val + 1 : ℕ) : ℝ) := by
      rw [← hv]
      push_cast
      linarith [t.property.2]
    have hleft' : s.2.val < j.val + 1 := by exact_mod_cast hleft
    have hright' : j.val + 1 < s.2.val + 1 := by exact_mod_cast hright
    omega

def real_interval_mesh (L : ℕ) (x : ℝ) (h₀ : 0 < x) (h₁ : x < L) :
    (∃ j : Fin (L - 1), x = ((j.val + 1 : ℕ) : ℝ)) ∨
      ∃ j : Fin L, ∃ t : Set.Ioo (0 : ℝ) 1, x = (j.val : ℝ) + t.val := by
  let k := ⌊x⌋₊
  have hk₀ : (k : ℝ) ≤ x := Nat.floor_le h₀.le
  have hk₁ : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hkL : k < L := by exact_mod_cast (lt_of_le_of_lt hk₀ h₁)
  by_cases hx : x = (k : ℝ)
  · have hkpos : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
    refine Or.inl ⟨⟨k - 1, by omega⟩, ?_⟩
    simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using hx
  · have hklt : (k : ℝ) < x := by
      rcases lt_or_eq_of_le hk₀ with hh | hh
      · exact hh
      · exact False.elim (hx hh.symm)
    refine Or.inr ⟨⟨k, hkL⟩, ⟨x - k, ⟨by linarith, by linarith⟩⟩, ?_⟩
    dsimp
    ring

def grid_cover {n m : ℕ} (G : NatMetricData n m) (p : MetricPoint n m) :
    (∃ v : GridNode G, gridNodePoint G v = p) ∨
      ∃ s : GridSegment G, ∃ t : Set.Ioo (0 : ℝ) 1,
        gridSegmentPoint G s ⟨t.val, ⟨t.property.1.le, t.property.2.le⟩⟩ = p := by
  rcases p with v | ⟨e, t⟩
  · exact Or.inl ⟨Sum.inl v, rfl⟩
  · have hL : 0 < (G.length e : ℝ) := by exact_mod_cast G.length_pos e
    have h₀ : 0 < t.val * (G.length e : ℝ) := mul_pos t.property.1 hL
    have h₁ : t.val * (G.length e : ℝ) < G.length e := by
      nlinarith [t.property.2]
    rcases real_interval_mesh (G.length e) (t.val * G.length e) h₀ h₁ with h | h
    · obtain ⟨j, hj⟩ := h
      refine Or.inl ⟨Sum.inr ⟨e, j⟩, ?_⟩
      apply congrArg (fun u : Set.Ioo (0 : ℝ) 1 => Sum.inr (e, u))
      apply Subtype.ext
      dsimp [gridNodePoint]
      apply (div_eq_iff (ne_of_gt hL)).mpr
      exact hj.symm
    · obtain ⟨j, u, hu⟩ := h
      refine Or.inr ⟨⟨e, j⟩, u, ?_⟩
      apply (metricCutPoint_eq_interior G.realData e _ (e, t)).mpr
      exact ⟨rfl, hu.symm⟩

end M3Tropical


namespace M3Tropical

def gridSegmentNode {n m : ℕ} (G : NatMetricData n m)
    (e : Fin m) (j : Fin (G.length e + 1)) : GridNode G :=
  if h₀ : j.val = 0 then Sum.inl (G.src e)
  else if h₁ : j.val = G.length e then Sum.inl (G.dst e)
  else Sum.inr ⟨e, ⟨j.val - 1, by omega⟩⟩

def gridSegmentNode_zero {n m : ℕ} (G : NatMetricData n m) (e : Fin m) :
    gridSegmentNode G e 0 = Sum.inl (G.src e) := by
  simp [gridSegmentNode]

def gridSegmentNode_last {n m : ℕ} (G : NatMetricData n m) (e : Fin m) :
    gridSegmentNode G e (Fin.last (G.length e)) = Sum.inl (G.dst e) := by
  simp [gridSegmentNode, ne_of_gt (G.length_pos e)]

def gridSegmentNode_point {n m : ℕ} (G : NatMetricData n m)
    (e : Fin m) (j : Fin (G.length e + 1)) :
    gridNodePoint G (gridSegmentNode G e j) =
      metricCutPoint G.realData e
        ⟨(j.val : ℝ), ⟨Nat.cast_nonneg _, by dsimp [NatMetricData.realData]; exact_mod_cast Nat.le_of_lt_succ j.isLt⟩⟩ := by
  classical
  unfold gridSegmentNode
  split_ifs with h₀ h₁
  · symm
    apply (metricCutPoint_eq_vertex _ _ _ _).mpr
    exact Or.inl ⟨by change (j.val : ℝ) = 0; rw [h₀]; norm_num, rfl⟩
  · symm
    apply (metricCutPoint_eq_vertex _ _ _ _).mpr
    exact Or.inr ⟨by dsimp [NatMetricData.realData]; exact_mod_cast h₁, rfl⟩
  · symm
    apply (metricCutPoint_eq_interior _ _ _ _).mpr
    refine ⟨rfl, ?_⟩
    dsimp [gridNodePoint, NatMetricData.realData]
    rw [div_mul_cancel₀ _ (by exact_mod_cast ne_of_gt (G.length_pos e))]
    congr 1
    omega

def gridSegmentPoint_zero {n m : ℕ} (G : NatMetricData n m)
    (s : GridSegment G) :
    gridSegmentPoint G s ⟨0, by norm_num⟩ =
      gridNodePoint G (gridSegmentNode G s.1 s.2.castSucc) := by
  rw [gridSegmentNode_point]
  unfold gridSegmentPoint
  apply congrArg (metricCutPoint G.realData s.1)
  apply Subtype.ext
  simp

def gridSegmentPoint_one {n m : ℕ} (G : NatMetricData n m)
    (s : GridSegment G) :
    gridSegmentPoint G s ⟨1, by norm_num⟩ =
      gridNodePoint G (gridSegmentNode G s.1 s.2.succ) := by
  rw [gridSegmentNode_point]
  unfold gridSegmentPoint
  apply congrArg (metricCutPoint G.realData s.1)
  apply Subtype.ext
  simp

def gridSegmentPoint_node_iff {n m : ℕ} (G : NatMetricData n m)
    (s : GridSegment G) (t : Set.Icc (0 : ℝ) 1) (v : GridNode G) :
    gridSegmentPoint G s t = gridNodePoint G v ↔
      (t.val = 0 ∧ gridSegmentNode G s.1 s.2.castSucc = v) ∨
      (t.val = 1 ∧ gridSegmentNode G s.1 s.2.succ = v) := by
  classical
  by_cases h₀ : t.val = 0
  · have ht : t = ⟨0, by norm_num⟩ := Subtype.ext h₀
    rw [ht, gridSegmentPoint_zero]
    simp only [gridNodePoint_injective G |>.eq_iff]
    simp
  · by_cases h₁ : t.val = 1
    · have ht : t = ⟨1, by norm_num⟩ := Subtype.ext h₁
      rw [ht, gridSegmentPoint_one]
      simp only [gridNodePoint_injective G |>.eq_iff]
      simp
    · have ht : t.val ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne t.property.1 (Ne.symm h₀),
          lt_of_le_of_ne t.property.2 h₁⟩
      exact iff_of_false (gridSegment_interior_not_node G s ⟨t.val, ht⟩ v)
        (by simp [h₀, h₁])

end M3Tropical


namespace M3Tropical

def unitClamp (x : ℝ) : ℝ := max 0 (min 1 x)

def unitClamp_bounds (x : ℝ) : 0 ≤ unitClamp x ∧ unitClamp x ≤ 1 := by
  unfold unitClamp
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

def unitClamp_eq_zero (x : ℝ) : unitClamp x = 0 ↔ x ≤ 0 := by
  unfold unitClamp
  constructor
  · intro h
    by_contra hn
    have hx : 0 < x := lt_of_not_ge hn
    have hh : 0 < min 1 x := lt_min (by norm_num) hx
    linarith [le_max_right (0 : ℝ) (min 1 x)]
  · intro h
    rw [min_eq_right (by linarith), max_eq_left h]

def unitClamp_eq_one (x : ℝ) : unitClamp x = 1 ↔ 1 ≤ x := by
  unfold unitClamp
  constructor
  · intro h
    by_contra hn
    have hx : x < 1 := lt_of_not_ge hn
    have hh : max 0 (min 1 x) < 1 :=
      max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _) hx)
    linarith
  · intro h
    rw [min_eq_left h]
    norm_num

def clip_increment_pos_one (x a : ℝ) :
    max 0 (x + 1 - a) - max 0 (x - a) = 1 - unitClamp (a - x) := by
  unfold unitClamp
  simp only [max_def, min_def]
  split_ifs <;> linarith

def clip_increment_neg_one (x a : ℝ) :
    max 0 (x - 1 - a) - max 0 (x - a) = -unitClamp (x - a) := by
  unfold unitClamp
  simp only [max_def, min_def]
  split_ifs <;> linarith

def clip_increment_pos_two (x a : ℝ) :
    max 0 (x + 2 - a) - max 0 (x - a) = 2 * (1 - unitClamp ((a - x) / 2)) := by
  unfold unitClamp
  simp only [max_def, min_def]
  split_ifs <;> linarith

def sum_fin_differences (L : ℕ) (f : Fin (L + 1) → ℝ) :
    ∑ j : Fin L, (f j.succ - f j.castSucc) = f (Fin.last L) - f 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_succ]
    have h := ih (fun i => f i.succ)
    simp only [Fin.succ_zero_eq_one] at *
    have heq : (∑ i : Fin L, (f i.succ.succ - f i.succ.castSucc)) =
        ∑ i : Fin L, (f i.succ.succ - f i.castSucc.succ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rfl
    rw [heq, h]
    have hlast : (Fin.last L).succ = Fin.last (L + 1) := rfl
    have hzero : (Fin.castSucc (0 : Fin (L + 1))) = 0 := rfl
    rw [hlast, hzero]
    ring

end M3Tropical


namespace M3Tropical

def clipTime (z δ : ℤ) (a : ℝ) : ℝ :=
  if δ = 0 then 0 else unitClamp ((a - (z : ℝ)) / (δ : ℝ))

def clipLeft (z δ : ℤ) (a : ℝ) : ℝ :=
  if 0 ≤ δ then clipTime z δ a else 0

def clipRight (z δ : ℤ) (a : ℝ) : ℝ :=
  if 0 ≤ δ then 1 else clipTime z δ a

def clipTime_bounds (z δ : ℤ) (a : ℝ) :
    0 ≤ clipTime z δ a ∧ clipTime z δ a ≤ 1 := by
  unfold clipTime
  split_ifs
  · norm_num
  · exact unitClamp_bounds _

def clipLeft_bounds (z δ : ℤ) (a : ℝ) :
    0 ≤ clipLeft z δ a ∧ clipLeft z δ a ≤ 1 := by
  unfold clipLeft
  split_ifs
  · exact clipTime_bounds _ _ _
  · norm_num

def clipRight_bounds (z δ : ℤ) (a : ℝ) :
    0 ≤ clipRight z δ a ∧ clipRight z δ a ≤ 1 := by
  unfold clipRight
  split_ifs
  · norm_num
  · exact clipTime_bounds _ _ _

def clipTime_zero_iff (z δ : ℤ) (a : ℝ) (hδ : δ ≠ 0) :
    clipTime z δ a = 0 ↔
      (0 < δ ∧ a ≤ (z : ℝ)) ∨ (δ < 0 ∧ (z : ℝ) ≤ a) := by
  rw [clipTime, if_neg hδ, unitClamp_eq_zero]
  rcases lt_or_gt_of_ne hδ with h | h
  · have hh : (δ : ℝ) < 0 := by exact_mod_cast h
    rw [div_nonpos_iff]
    constructor
    · rintro (⟨ha, hd⟩ | ⟨ha, hd⟩)
      · exact Or.inr ⟨h, by linarith⟩
      · exact False.elim (by linarith)
    · rintro (⟨ha, hd⟩ | ⟨ha, hd⟩)
      · omega
      · exact Or.inl ⟨by linarith, hh.le⟩
  · have hh : 0 < (δ : ℝ) := by exact_mod_cast h
    rw [div_nonpos_iff]
    constructor
    · rintro (⟨ha, hd⟩ | ⟨ha, hd⟩)
      · exact False.elim (by linarith)
      · exact Or.inl ⟨h, by linarith⟩
    · rintro (⟨ha, hd⟩ | ⟨ha, hd⟩)
      · exact Or.inr ⟨by linarith, hh.le⟩
      · omega

def clipTime_one_iff (z δ : ℤ) (a : ℝ) (hδ : δ ≠ 0) :
    clipTime z δ a = 1 ↔
      (0 < δ ∧ (z + δ : ℤ) ≤ a) ∨ (δ < 0 ∧ a ≤ (z + δ : ℤ)) := by
  rw [clipTime, if_neg hδ, unitClamp_eq_one]
  rcases lt_or_gt_of_ne hδ with h | h
  · have hh : (δ : ℝ) < 0 := by exact_mod_cast h
    rw [le_div_iff_of_neg hh]
    push_cast
    constructor
    · intro ha
      exact Or.inr ⟨h, by linarith⟩
    · rintro (⟨ha, hd⟩ | ⟨ha, hd⟩)
      · omega
      · linarith
  · have hh : 0 < (δ : ℝ) := by exact_mod_cast h
    rw [le_div_iff₀ hh]
    push_cast
    constructor
    · intro ha
      exact Or.inl ⟨h, by linarith⟩
    · rintro (⟨ha, hd⟩ | ⟨ha, hd⟩)
      · linarith
      · omega

def clip_cell_increment (z δ : ℤ) (a : ℝ)
    (hδ : δ = 0 ∨ δ = 1 ∨ δ = -1 ∨ δ = 2) :
    max 0 ((z + δ : ℤ) - a) - max 0 ((z : ℝ) - a) =
      (δ : ℝ) * (clipRight z δ a - clipLeft z δ a) := by
  rcases hδ with rfl | rfl | rfl | rfl
  · simp
  · simpa [clipRight, clipLeft, clipTime] using clip_increment_pos_one (z : ℝ) a
  · simpa [clipRight, clipLeft, clipTime, div_neg, sub_eq_add_neg] using clip_increment_neg_one (z : ℝ) a
  · simpa [clipRight, clipLeft, clipTime] using clip_increment_pos_two (z : ℝ) a

def meshHingePoint {n m : ℕ} (G : NatMetricData n m)
    (value : GridNode G → ℤ) (a : ℝ)
    (e : Fin m) (i : Fin (G.length e) × Bool) :
    Set.Icc (0 : ℝ) (G.realData.length e) :=
  let z := value (gridSegmentNode G e i.1.castSucc)
  let δ := value (gridSegmentNode G e i.1.succ) - z
  let r := if i.2 then clipRight z δ a else clipLeft z δ a
  ⟨(i.1.val : ℝ) + r, by
    have hr : 0 ≤ r ∧ r ≤ 1 := by
      dsimp [r]
      split_ifs
      · exact clipRight_bounds _ _ _
      · exact clipLeft_bounds _ _ _
    have hj : (i.1.val : ℝ) + 1 ≤ (G.length e : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt i.1.isLt
    constructor
    · exact add_nonneg (Nat.cast_nonneg _) hr.1
    · dsimp [NatMetricData.realData]
      linarith [hr.2]⟩

def meshHingeWeight {n m : ℕ} (G : NatMetricData n m)
    (value : GridNode G → ℤ) (e : Fin m) (i : Fin (G.length e) × Bool) : ℤ :=
  let δ := value (gridSegmentNode G e i.1.succ) -
    value (gridSegmentNode G e i.1.castSucc)
  if i.2 then -δ else δ

def hinge_at_zero (a : ℝ) (ha : 0 ≤ a) : hinge a 0 = 0 := by
  unfold hinge
  exact max_eq_left (by linarith)

def hinge_at_end (L a : ℝ) (ha : a ≤ L) : hinge a L = L - a := by
  unfold hinge
  exact max_eq_right (sub_nonneg.mpr ha)

def meshHinges_start {n m : ℕ} (G : NatMetricData n m)
    (value : GridNode G → ℤ) (a : ℝ) (e : Fin m) :
    edgeHinges G.realData
      (fun f => max 0 ((value (Sum.inl (G.src f)) : ℝ) - a))
      (meshHingePoint G value a) (meshHingeWeight G value) e 0 =
        max 0 ((value (Sum.inl (G.src e)) : ℝ) - a) := by
  simp [edgeHinges, hinge_at_zero _ (meshHingePoint G value a e _).property.1]

def meshHinges_end {n m : ℕ} (G : NatMetricData n m)
    (value : GridNode G → ℤ)
    (hδ : ∀ (e : Fin m) (j : Fin (G.length e)),
      let δ := value (gridSegmentNode G e j.succ) -
        value (gridSegmentNode G e j.castSucc)
      δ = 0 ∨ δ = 1 ∨ δ = -1 ∨ δ = 2)
    (a : ℝ) (e : Fin m) :
    edgeHinges G.realData
      (fun f => max 0 ((value (Sum.inl (G.src f)) : ℝ) - a))
      (meshHingePoint G value a) (meshHingeWeight G value) e (G.realData.length e) =
        max 0 ((value (Sum.inl (G.dst e)) : ℝ) - a) := by
  classical
  unfold edgeHinges
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have hsum : (∑ j : Fin (G.length e),
      ((meshHingeWeight G value e (j, true) : ℝ) *
        hinge (meshHingePoint G value a e (j, true)).val (G.realData.length e) +
      (meshHingeWeight G value e (j, false) : ℝ) *
        hinge (meshHingePoint G value a e (j, false)).val (G.realData.length e))) =
      max 0 ((value (Sum.inl (G.dst e)) : ℝ) - a) -
        max 0 ((value (Sum.inl (G.src e)) : ℝ) - a) := by
    calc
      _ = ∑ j : Fin (G.length e),
          (max 0 ((value (gridSegmentNode G e j.succ) : ℝ) - a) -
            max 0 ((value (gridSegmentNode G e j.castSucc) : ℝ) - a)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hinge_at_end _ _ (meshHingePoint G value a e (j, true)).property.2,
          hinge_at_end _ _ (meshHingePoint G value a e (j, false)).property.2]
        have hc := clip_cell_increment (value (gridSegmentNode G e j.castSucc))
          (value (gridSegmentNode G e j.succ) - value (gridSegmentNode G e j.castSucc))
          a (hδ e j)
        have hz : value (gridSegmentNode G e j.castSucc) +
            (value (gridSegmentNode G e j.succ) - value (gridSegmentNode G e j.castSucc)) =
              value (gridSegmentNode G e j.succ) := by omega
        rw [hz] at hc
        rw [hc]
        simp only [meshHingeWeight, meshHingePoint, Bool.false_eq_true,
          ↓reduceIte, Int.cast_neg]
        ring
      _ = _ := by
        rw [sum_fin_differences (G.length e)
          (fun j => max 0 ((value (gridSegmentNode G e j) : ℝ) - a))]
        simp only [gridSegmentNode_zero, gridSegmentNode_last]
  rw [hsum]
  ring

end M3Tropical


namespace M3Tropical

def gridDelta {n m : ℕ} (G : NatMetricData n m)
    (value : GridNode G → ℤ) (s : GridSegment G) : ℤ :=
  value (gridSegmentNode G s.1 s.2.succ) -
    value (gridSegmentNode G s.1 s.2.castSucc)

def meshClipData {n m : ℕ} (G : NatMetricData n m) (value : GridNode G → ℤ) :
    ClipData (gridNodePoint G) (GridSegment G) where
  value := value
  low := fun s => if 0 ≤ gridDelta G value s then
    gridSegmentNode G s.1 s.2.castSucc else gridSegmentNode G s.1 s.2.succ
  high := fun s => if 0 ≤ gridDelta G value s then
    gridSegmentNode G s.1 s.2.succ else gridSegmentNode G s.1 s.2.castSucc
  weight := fun s => if 0 ≤ gridDelta G value s then
    gridDelta G value s else -gridDelta G value s
  weight_nonneg := by
    intro s
    split_ifs with h
    · exact h
    · omega
  weight_eq := by
    intro s
    split_ifs <;> simp only [gridDelta] <;> omega
  cut := fun a s => gridSegmentPoint G s
    ⟨clipTime (value (gridSegmentNode G s.1 s.2.castSucc)) (gridDelta G value s) a,
      clipTime_bounds _ _ _⟩
  cut_node := by
    intro s hw a v
    have hne : gridDelta G value s ≠ 0 := by
      intro heq
      simp [heq] at hw
    rw [gridSegmentPoint_node_iff]
    rw [clipTime_zero_iff _ _ _ hne, clipTime_one_iff _ _ _ hne]
    have hz : value (gridSegmentNode G s.1 s.2.castSucc) +
        gridDelta G value s = value (gridSegmentNode G s.1 s.2.succ) := by
      unfold gridDelta
      omega
    by_cases h : 0 ≤ gridDelta G value s
    · have hpos : 0 < gridDelta G value s := by omega
      simp [h, hpos, not_lt.mpr h, hz]
    · have hneg : gridDelta G value s < 0 := by omega
      simp [h, hneg, not_lt.mpr (show gridDelta G value s ≤ 0 by omega), hz,
        or_comm]

def meshIntegerBase {n m : ℕ} (G : NatMetricData n m)
    (value : GridNode G → ℤ) (v : GridNode G) : ℤ :=
  ∑ s : GridSegment G,
    let δ := gridDelta G value s
    let lo := if 0 ≤ δ then gridSegmentNode G s.1 s.2.castSucc
      else gridSegmentNode G s.1 s.2.succ
    let hi := if 0 ≤ δ then gridSegmentNode G s.1 s.2.succ
      else gridSegmentNode G s.1 s.2.castSucc
    let w := if 0 ≤ δ then δ else -δ
    (if lo = v then w else 0) - (if hi = v then w else 0)

def meshIntegerBase_eq {n m : ℕ} (G : NatMetricData n m)
    (value : GridNode G → ℤ) (v : GridNode G) :
    (meshClipData G value).baseDivisor v = meshIntegerBase G value v := rfl

def mesh_cell_divisor {n m : ℕ} (G : NatMetricData n m)
    (value : GridNode G → ℤ) (a : ℝ) (e : Fin m) (j : Fin (G.length e)) :
    hingeDivisor G.realData e (meshHingePoint G value a e (j, true))
        (meshHingeWeight G value e (j, true)) +
      hingeDivisor G.realData e (meshHingePoint G value a e (j, false))
        (meshHingeWeight G value e (j, false)) =
      Finsupp.single ((meshClipData G value).cut a ⟨e, j⟩)
        ((meshClipData G value).weight ⟨e, j⟩) -
      Finsupp.single (gridNodePoint G ((meshClipData G value).high ⟨e, j⟩))
        ((meshClipData G value).weight ⟨e, j⟩) := by
  classical
  let z := value (gridSegmentNode G e j.castSucc)
  let δ := gridDelta G value ⟨e, j⟩
  have hwT : meshHingeWeight G value e (j, true) = -δ := rfl
  have hwF : meshHingeWeight G value e (j, false) = δ := rfl
  by_cases hδ : 0 ≤ δ
  · have hleft : metricCutPoint G.realData e
        (meshHingePoint G value a e (j, false)) =
          (meshClipData G value).cut a ⟨e, j⟩ := by
      apply congrArg (metricCutPoint G.realData e)
      apply Subtype.ext
      change (j.val : ℝ) + clipLeft z δ a = (j.val : ℝ) + clipTime z δ a
      rw [clipLeft, if_pos hδ]
    have hright : metricCutPoint G.realData e
        (meshHingePoint G value a e (j, true)) =
          gridNodePoint G (gridSegmentNode G e j.succ) := by
      rw [gridSegmentNode_point]
      apply congrArg (metricCutPoint G.realData e)
      apply Subtype.ext
      change (j.val : ℝ) + clipRight z δ a = ((j.val + 1 : ℕ) : ℝ)
      rw [clipRight, if_pos hδ]
      norm_num
    have hcW : (meshClipData G value).weight ⟨e, j⟩ = δ := by
      change (if 0 ≤ δ then δ else -δ) = δ
      rw [if_pos hδ]
    have hcH : (meshClipData G value).high ⟨e, j⟩ =
        gridSegmentNode G e j.succ := by
      change (if 0 ≤ δ then _ else _) = _
      rw [if_pos hδ]
    simp only [hingeDivisor, hwT, hwF, hleft, hright, hcW, hcH,
      Finsupp.single_neg]
    abel
  · have hright : metricCutPoint G.realData e
        (meshHingePoint G value a e (j, true)) =
          (meshClipData G value).cut a ⟨e, j⟩ := by
      apply congrArg (metricCutPoint G.realData e)
      apply Subtype.ext
      change (j.val : ℝ) + clipRight z δ a = (j.val : ℝ) + clipTime z δ a
      rw [clipRight, if_neg hδ]
    have hleft : metricCutPoint G.realData e
        (meshHingePoint G value a e (j, false)) =
          gridNodePoint G (gridSegmentNode G e j.castSucc) := by
      rw [gridSegmentNode_point]
      apply congrArg (metricCutPoint G.realData e)
      apply Subtype.ext
      change (j.val : ℝ) + clipLeft z δ a = (j.val : ℝ)
      rw [clipLeft, if_neg hδ, add_zero]
    have hcW : (meshClipData G value).weight ⟨e, j⟩ = -δ := by
      change (if 0 ≤ δ then δ else -δ) = -δ
      rw [if_neg hδ]
    have hcH : (meshClipData G value).high ⟨e, j⟩ =
        gridSegmentNode G e j.castSucc := by
      change (if 0 ≤ δ then _ else _) = _
      rw [if_neg hδ]
    simp only [hingeDivisor, hwT, hwF, hleft, hright, hcW, hcH,
      Finsupp.single_neg]
    abel

def meshClipData_principal {n m : ℕ} (G : NatMetricData n m)
    (value : GridNode G → ℤ)
    (hδ : ∀ (e : Fin m) (j : Fin (G.length e)),
      let δ := value (gridSegmentNode G e j.succ) -
        value (gridSegmentNode G e j.castSucc)
      δ = 0 ∨ δ = 1 ∨ δ = -1 ∨ δ = 2)
    (a : ℝ) : MetricPrincipal G.realData ((meshClipData G value).cutDivisor a) := by
  classical
  have h := edgeHinges_principal G.realData
    (fun v => max 0 ((value (Sum.inl v) : ℝ) - a))
    (fun e => max 0 ((value (Sum.inl (G.src e)) : ℝ) - a))
    (meshHingePoint G value a) (meshHingeWeight G value)
    (meshHinges_start G value a) (meshHinges_end G value hδ a)
  have heq : (∑ e, ∑ i, hingeDivisor G.realData e
      (meshHingePoint G value a e i) (meshHingeWeight G value e i)) =
      (meshClipData G value).cutDivisor a := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [mesh_cell_divisor]
    rw [ClipData.cutDivisor, Fintype.sum_sigma]
  rwa [heq] at h

end M3Tropical


namespace M3Tropical

def unitClamp_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    unitClamp t = t := by
  unfold unitClamp
  rw [min_eq_right ht.2, max_eq_right ht.1]

def clipTime_at_value (z δ : ℤ) (hδ : δ ≠ 0)
    (t : Set.Icc (0 : ℝ) 1) :
    clipTime z δ ((z : ℝ) + (δ : ℝ) * t.val) = t.val := by
  rw [clipTime, if_neg hδ]
  have hd : (δ : ℝ) ≠ 0 := by exact_mod_cast hδ
  have heq : ((z : ℝ) + (δ : ℝ) * t.val - z) / (δ : ℝ) = t.val := by
    field_simp
    ring
  rw [heq]
  exact unitClamp_of_mem t.property

def meshClipData_hits_segment {n m : ℕ} (G : NatMetricData n m)
    (value : GridNode G → ℤ) (s : GridSegment G)
    (hδ : gridDelta G value s ≠ 0) (t : Set.Icc (0 : ℝ) 1) :
    (meshClipData G value).cut
      ((value (gridSegmentNode G s.1 s.2.castSucc) : ℝ) +
        (gridDelta G value s : ℝ) * t.val) s = gridSegmentPoint G s t := by
  unfold meshClipData
  dsimp only
  congr 1
  apply Subtype.ext
  exact clipTime_at_value _ _ hδ t

def mesh_positive_rank {n m : ℕ} (G : NatMetricData n m)
    {I : Type*} (values : I → GridNode G → ℤ)
    (d : GridNode G → ℤ) (hd : ∀ v, 0 ≤ d v)
    (hslopes : ∀ i (e : Fin m) (j : Fin (G.length e)),
      let δ := values i (gridSegmentNode G e j.succ) -
        values i (gridSegmentNode G e j.castSucc)
      δ = 0 ∨ δ = 1 ∨ δ = -1 ∨ δ = 2)
    (hbase : ∀ i v, 0 ≤ d v + (meshClipData G (values i)).baseDivisor v)
    (hnode : ∀ v, ∃ i, 1 ≤ d v + (meshClipData G (values i)).incoming v)
    (hsegment : ∀ s, ∃ i, gridDelta G (values i) s ≠ 0) :
    MetricPositiveRank G.realData (nodeDivisor (gridNodePoint G) d) := by
  classical
  apply positiveRank_of_principal_family
  intro p
  rcases grid_cover G p with ⟨v, rfl⟩ | ⟨s, t, rfl⟩
  · obtain ⟨i, hi⟩ := hnode v
    let C := meshClipData G (values i)
    refine ⟨C.cutDivisor (values i v : ℝ),
      meshClipData_principal G (values i) (hslopes i) (values i v : ℝ), ?_, ?_⟩
    · exact C.effective_clipping (gridNodePoint_injective G) d hd (hbase i) (values i v : ℝ)
    · exact C.clipping_hits_node (gridNodePoint_injective G) d v hi
  · obtain ⟨i, hi⟩ := hsegment s
    let C := meshClipData G (values i)
    let a := (values i (gridSegmentNode G s.1 s.2.castSucc) : ℝ) +
      (gridDelta G (values i) s : ℝ) * t.val
    let p := gridSegmentPoint G s ⟨t.val, ⟨t.property.1.le, t.property.2.le⟩⟩
    have hoff : ∀ v, gridNodePoint G v ≠ p := by
      intro v heq
      exact gridSegment_interior_not_node G s t v heq.symm
    have hw : 0 < C.weight s := by
      change 0 < (if 0 ≤ gridDelta G (values i) s then
        gridDelta G (values i) s else -gridDelta G (values i) s)
      split_ifs <;> omega
    refine ⟨C.cutDivisor a, meshClipData_principal G (values i) (hslopes i) a, ?_, ?_⟩
    · exact C.effective_clipping (gridNodePoint_injective G) d hd (hbase i) a
    · apply C.clipping_hits_off d p hoff s a
      · exact meshClipData_hits_segment G (values i) s hi
          ⟨t.val, ⟨t.property.1.le, t.property.2.le⟩⟩
      · exact hw

end M3Tropical


namespace M3Tropical.Example

open OMA.S_arxiv_2511_20805

def lattice (m3Index0 : Fin 13) : LatticePoint :=
  match m3Index0.val with
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (0, 3)
  | 4 => (0, 4)
  | 5 => (1, 1)
  | 6 => (1, 2)
  | 7 => (1, 3)
  | 8 => (2, 1)
  | 9 => (2, 2)
  | 10 => (2, 3)
  | 11 => (3, 2)
  | 12 => (4, 2)
  | _ => (0, 0)

def P : Finset LatticePoint := Finset.univ.image lattice

def heightValues (m3Index0 : Fin 13) : ℤ :=
  match m3Index0.val with
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 8
  | 4 => 16
  | 5 => 0
  | 6 => -2
  | 7 => 2
  | 8 => 10
  | 9 => 4
  | 10 => 0
  | 11 => 16
  | 12 => 30
  | _ => 0

def heightZ (p : LatticePoint) : ℤ :=
  if p = (0, 2) then 2 else
  if p = (0, 3) then 8 else
  if p = (0, 4) then 16 else
  if p = (1, 2) then -2 else
  if p = (1, 3) then 2 else
  if p = (2, 1) then 10 else
  if p = (2, 2) then 4 else
  if p = (3, 2) then 16 else
  if p = (4, 2) then 30 else 0

def height (p : LatticePoint) : ℝ := heightZ p

def height_at_lattice : ∀ i, heightZ (lattice i) = heightValues i := by decide +kernel

def lattice_mem (i : Fin 13) : lattice i ∈ P :=
  Finset.mem_image_of_mem lattice (Finset.mem_univ i)

def mem_P_iff (p : LatticePoint) :
    p ∈ P ↔ 0 ≤ p.1 ∧ p.1 ≤ 2 * p.2 ∧ p.1 + 2 * p.2 ≤ 8 := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    fin_cases i <;> norm_num [lattice]
  · rcases p with ⟨x, y⟩
    intro h
    have hx₀ : 0 ≤ x := h.1
    have hx₁ : x ≤ 4 := by omega
    have hy₀ : 0 ≤ y := by omega
    have hy₁ : y ≤ 4 := by omega
    interval_cases x <;> interval_cases y <;> first | omega | decide +kernel

def region : Set PlanePoint :=
  {x | 0 ≤ x.1 ∧ x.1 ≤ 2 * x.2 ∧ x.1 + 2 * x.2 ≤ 8}

def region_convex : Convex ℝ region := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx₀, hx₁, hx₂⟩
  rcases hy with ⟨hy₀, hy₁, hy₂⟩
  change 0 ≤ a * x.1 + b * y.1 ∧
    a * x.1 + b * y.1 ≤ 2 * (a * x.2 + b * y.2) ∧
    a * x.1 + b * y.1 + 2 * (a * x.2 + b * y.2) ≤ 8
  refine ⟨add_nonneg (mul_nonneg ha hx₀) (mul_nonneg hb hy₀), ?_, ?_⟩
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx₁),
      mul_nonneg hb (sub_nonneg.mpr hy₁)]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx₂),
      mul_nonneg hb (sub_nonneg.mpr hy₂)]

def polygon_subset_region : polygon P ⊆ region := by
  apply convexHull_min
  · rintro x ⟨p, hp, rfl⟩
    have h := (mem_P_iff p).mp hp
    change 0 ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * (p.2 : ℝ) ∧
      (p.1 : ℝ) + 2 * (p.2 : ℝ) ≤ 8
    exact_mod_cast h
  · exact region_convex

def corners : Fin 3 → LatticePoint := ![(0, 0), (0, 4), (4, 2)]

def region_subset_polygon : region ⊆ polygon P := by
  intro x hx
  rcases hx with ⟨hx₀, hx₁, hx₂⟩
  let w : Fin 3 → ℝ :=
    ![1 - x.2 / 4 - x.1 / 8, x.2 / 4 - x.1 / 8, x.1 / 4]
  let v : Fin 3 → PlanePoint := fun i => toPlane (corners i)
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i hi
    fin_cases i <;> dsimp [w] <;> linarith
  have hsum : ∑ i : Fin 3, w i = 1 := by
    norm_num [Fin.sum_univ_succ, w] <;> ring
  have hv : ∀ i ∈ (Finset.univ : Finset (Fin 3)), v i ∈ polygon P := by
    intro i hi
    have hmem : corners i ∈ P := by fin_cases i <;> decide +kernel
    exact subset_convexHull ℝ _ ⟨corners i, hmem, rfl⟩
  have h := (convex_convexHull ℝ (toPlane '' (P : Set LatticePoint))).sum_mem
    (t := Finset.univ) (w := w) (z := v) hw hsum hv
  have hvsum : ∑ i : Fin 3, w i • v i = x := by
    ext <;> norm_num [Fin.sum_univ_succ, w, v, corners, toPlane] <;> ring
  change x ∈ convexHull ℝ (toPlane '' (P : Set LatticePoint))
  rw [hvsum] at h
  exact h

def polygon_eq_region : polygon P = region :=
  Set.Subset.antisymm polygon_subset_region region_subset_polygon

def full_polygon : FullLatticePolygon P := by
  refine ⟨?_, ?_⟩
  · refine ⟨(0, 0), by decide +kernel, (0, 4), by decide +kernel, (4, 2), by decide +kernel, ?_⟩
    norm_num [cross]
  · intro p
    rw [polygon_eq_region]
    change p ∈ P ↔
      0 ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * (p.2 : ℝ) ∧
        (p.1 : ℝ) + 2 * (p.2 : ℝ) ≤ 8
    rw [mem_P_iff]
    norm_cast

end M3Tropical.Example


namespace M3Tropical.Example

open OMA.S_arxiv_2511_20805

def strictRegion : Set PlanePoint :=
  {x | 0 < x.1 ∧ x.1 < 2 * x.2 ∧ x.1 + 2 * x.2 < 8}

def interior_region : interior region = strictRegion := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨ε, hε, hball⟩ :=
      Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hhalf : 0 < ε / 2 := by positivity
    have hdist (r : ℝ) : dist (x.1 + r, x.2) x = |r| := by
      simp [Prod.dist_eq, Real.dist_eq]
    have hplus : (x.1 + ε / 2, x.2) ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, hdist, abs_of_pos hhalf]
      linarith
    have hminus : (x.1 + -(ε / 2), x.2) ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, hdist, abs_neg, abs_of_pos hhalf]
      linarith
    rcases hball hplus with ⟨hp₀, hp₁, hp₂⟩
    rcases hball hminus with ⟨hm₀, hm₁, hm₂⟩
    change 0 < x.1 ∧ x.1 < 2 * x.2 ∧ x.1 + 2 * x.2 < 8
    refine ⟨?_, ?_, ?_⟩ <;> dsimp at * <;> linarith
  · have h₀ : IsOpen {x : PlanePoint | 0 < x.1} :=
      isOpen_lt continuous_const continuous_fst
    have h₁ : IsOpen {x : PlanePoint | x.1 < 2 * x.2} :=
      isOpen_lt continuous_fst (by fun_prop)
    have h₂ : IsOpen {x : PlanePoint | x.1 + 2 * x.2 < 8} :=
      isOpen_lt (by fun_prop) continuous_const
    have hopen : IsOpen strictRegion := h₀.inter (h₁.inter h₂)
    apply interior_maximal _ hopen
    intro x hx
    exact ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩

def I : Finset LatticePoint := {(1, 1), (1, 2), (1, 3), (2, 2), (3, 2)}

def interior_lattice_eq : interiorLatticePoints P = I := by
  classical
  unfold interiorLatticePoints
  calc
    P.filter (fun p => toPlane p ∈ interior (polygon P)) =
        P.filter (fun p => 0 < p.1 ∧ p.1 < 2 * p.2 ∧ p.1 + 2 * p.2 < 8) := by
      apply Finset.filter_congr
      intro p hp
      rw [polygon_eq_region, interior_region]
      change (0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 2 * (p.2 : ℝ) ∧
        (p.1 : ℝ) + 2 * (p.2 : ℝ) < 8) ↔ _
      norm_cast
    _ = I := by decide +kernel

def I_nonempty : I.Nonempty := ⟨(1, 1), by decide +kernel⟩

def I_noncollinear : Noncollinear I := by
  refine ⟨(1, 1), by decide +kernel, (1, 2), by decide +kernel, (2, 2), by decide +kernel, ?_⟩
  norm_num [cross]

def I_width_two : LatticeWidth I 2 := by
  refine ⟨?_, ?_⟩
  · refine ⟨(1, 0), by decide +kernel, ?_⟩
    decide +kernel
  · intro b hb
    obtain ⟨v, hne, hv⟩ := hb
    have hxp := hv (3, 2) (by decide +kernel) (1, 2) (by decide +kernel)
    have hxm := hv (1, 2) (by decide +kernel) (3, 2) (by decide +kernel)
    have hyp := hv (1, 3) (by decide +kernel) (1, 1) (by decide +kernel)
    have hym := hv (1, 1) (by decide +kernel) (1, 3) (by decide +kernel)
    norm_num at hxp hxm hyp hym
    by_contra h
    have hb₁ : (b : ℤ) ≤ 1 := by omega
    have hx : v.1 = 0 := by omega
    have hy : v.2 = 0 := by omega
    exact hne (Prod.ext hx hy)

end M3Tropical.Example


namespace M3Tropical.Example

open OMA.S_arxiv_2511_20805

def exposed_mem {S U : Set PlanePoint} {v : PlanePoint}
    (hU : Convex ℝ U) (hvU : v ∉ U)
    (hS : ∀ p ∈ S, p ≠ v → p ∈ U)
    (hv : v ∈ convexHull ℝ S) : v ∈ S := by
  by_contra h
  have hsub : S ⊆ U := by
    intro p hp
    apply hS p hp
    intro heq
    exact h (heq ▸ hp)
  exact hvU (convexHull_min hsub hU hv)

def zero_strict_support (q : PlanePoint) (hq : q ∈ region) (hne : q ≠ (0, 0)) :
    0 < q.1 + q.2 := by
  rcases hq with ⟨h₀, h₁, h₂⟩
  by_contra h
  have hx : q.1 = 0 := by linarith
  have hy : q.2 = 0 := by linarith
  exact hne (Prod.ext hx hy)

def top_strict_support (q : PlanePoint) (hq : q ∈ region) (hne : q ≠ (0, 4)) :
    q.2 < 4 := by
  rcases hq with ⟨h₀, h₁, h₂⟩
  by_contra h
  have hx : q.1 = 0 := by linarith
  have hy : q.2 = 4 := by linarith
  exact hne (Prod.ext hx hy)

def right_strict_support (q : PlanePoint) (hq : q ∈ region) (hne : q ≠ (4, 2)) :
    q.1 < 4 := by
  rcases hq with ⟨h₀, h₁, h₂⟩
  by_contra h
  have hx : q.1 = 4 := by linarith
  have hy : q.2 = 2 := by linarith
  exact hne (Prod.ext hx hy)

def cornerSet : Finset LatticePoint := {(0, 0), (0, 4), (4, 2)}

def corner_cross (a b c : LatticePoint)
    (ha : a ∈ cornerSet) (hb : b ∈ cornerSet) (hc : c ∈ cornerSet) :
    (cross (b - a) (c - a)).natAbs = 0 ∨
      (cross (b - a) (c - a)).natAbs = 16 := by
  simp only [cornerSet, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> norm_num [cross]

def not_double_upsilon : ¬ IsDoubleUpsilon P := by
  classical
  rintro ⟨o, u, v, hdet, hpoly⟩
  let a := o - (2 : ℤ) • u - (2 : ℤ) • v
  let b := o + (2 : ℤ) • u
  let c := o + (2 : ℤ) • v
  let T : Finset PlanePoint := {toPlane a, toPlane b, toPlane c}
  let S : Finset PlanePoint := {(0, 0), (0, 4), (4, 2)}
  have hHull : convexHull ℝ (T : Set PlanePoint) = region := by
    simpa [T, a, b, c] using hpoly.symm.trans polygon_eq_region
  have hT : ∀ p ∈ T, p ∈ region := by
    intro p hp
    rw [← hHull]
    exact subset_convexHull ℝ _ hp
  have hzero : (0, 0) ∈ T := by
    apply exposed_mem
      (U := {q : PlanePoint | 0 < q.1 + q.2})
    · apply convex_halfSpace_gt
      exact ⟨by intro x y; change (x.1 + y.1) + (x.2 + y.2) =
          (x.1 + x.2) + (y.1 + y.2); ring,
        by intro r x; change r * x.1 + r * x.2 = r * (x.1 + x.2); ring⟩
    · norm_num
    · intro p hp hne
      exact zero_strict_support p (hT p hp) hne
    · rw [hHull]
      norm_num [region]
  have htop : (0, 4) ∈ T := by
    apply exposed_mem (U := {q : PlanePoint | q.2 < 4})
    · exact convex_halfSpace_lt ⟨fun x y => rfl, fun r x => rfl⟩ 4
    · norm_num
    · intro p hp hne
      exact top_strict_support p (hT p hp) hne
    · rw [hHull]
      norm_num [region]
  have hright : (4, 2) ∈ T := by
    apply exposed_mem (U := {q : PlanePoint | q.1 < 4})
    · exact convex_halfSpace_lt ⟨fun x y => rfl, fun r x => rfl⟩ 4
    · norm_num
    · intro p hp hne
      exact right_strict_support p (hT p hp) hne
    · rw [hHull]
      norm_num [region]
  have hsub : S ⊆ T := by
    simpa [S, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      using And.intro hzero (And.intro htop hright)
  have hcard : T.card ≤ 3 := by
    have h₁ := Finset.card_insert_le (toPlane a) ({toPlane b, toPlane c} : Finset PlanePoint)
    have h₂ := Finset.card_insert_le (toPlane b) ({toPlane c} : Finset PlanePoint)
    norm_num at h₂
    dsimp [T]
    omega
  have hScard : S.card = 3 := by norm_num [S]
  have hST : S = T := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hconvert : ∀ z : LatticePoint, toPlane z ∈ S → z ∈ cornerSet := by
    intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_singleton,
      toPlane, Prod.mk.injEq] at hz
    simp only [cornerSet, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    exact_mod_cast hz
  have ha : a ∈ cornerSet := hconvert a (by rw [hST]; simp [T])
  have hb : b ∈ cornerSet := hconvert b (by rw [hST]; simp [T])
  have hc : c ∈ cornerSet := hconvert c (by rw [hST]; simp [T])
  have hid : cross (b - a) (c - a) = 12 * cross u v := by
    simp [a, b, c, cross, smul_eq_mul]
    ring
  have habs := congrArg Int.natAbs hid
  rw [Int.natAbs_mul, hdet] at habs
  norm_num at habs
  rcases corner_cross a b c ha hb hc with h | h <;> omega

def expected_unique (d : ℕ) (h : ExpectedGonality P d) : d = 4 := by
  dsimp only [ExpectedGonality] at h
  rw [interior_lattice_eq] at h
  rcases h with h | h | h | h
  · exact False.elim (I_nonempty.ne_empty h.1)
  · exact False.elim (h.2.1 I_noncollinear)
  · exact False.elim (not_double_upsilon h.1)
  · obtain ⟨hI, hP, w, hw, hd⟩ := h
    have heq : w = 2 := IsLeast.unique hw I_width_two
    omega

end M3Tropical.Example


namespace M3Tropical.Example

open OMA.S_arxiv_2511_20805

def vertexPositionZ (m3Index0 : Fin 16) : LatticePoint :=
  match m3Index0.val with
  | 0 => (2, 0)
  | 1 => (-2, 2)
  | 2 => (-10, 10)
  | 3 => (4, -2)
  | 4 => (6, -6)
  | 5 => (4, -4)
  | 6 => (6, -8)
  | 7 => (2, -12)
  | 8 => (-4, 2)
  | 9 => (-10, 6)
  | 10 => (-8, 4)
  | 11 => (2, -4)
  | 12 => (-12, 6)
  | 13 => (-14, 8)
  | 14 => (-12, 4)
  | 15 => (-14, 2)
  | _ => (2, 0)

def vertexPosition (i : Fin 16) : PlanePoint := toPlane (vertexPositionZ i)

def faceIndex (m3Index0 : Fin 16) (m3Index1 : Fin 3) : Fin 13 :=
  match m3Index0.val, m3Index1.val with
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 6
  | 1, 0 => 0
  | 1, 1 => 5
  | 1, 2 => 6
  | 2, 0 => 0
  | 2, 1 => 5
  | 2, 2 => 8
  | 3, 0 => 1
  | 3, 1 => 2
  | 3, 2 => 6
  | 4, 0 => 2
  | 4, 1 => 3
  | 4, 2 => 7
  | 5, 0 => 2
  | 5, 1 => 6
  | 5, 2 => 7
  | 6, 0 => 3
  | 6, 1 => 4
  | 6, 2 => 7
  | 7, 0 => 4
  | 7, 1 => 7
  | 7, 2 => 10
  | 8, 0 => 5
  | 8, 1 => 6
  | 8, 2 => 10
  | 9, 0 => 5
  | 9, 1 => 8
  | 9, 2 => 9
  | 10, 0 => 5
  | 10, 1 => 9
  | 10, 2 => 10
  | 11, 0 => 6
  | 11, 1 => 7
  | 11, 2 => 10
  | 12, 0 => 8
  | 12, 1 => 9
  | 12, 2 => 11
  | 13, 0 => 8
  | 13, 1 => 11
  | 13, 2 => 12
  | 14, 0 => 9
  | 14, 1 => 10
  | 14, 2 => 11
  | 15, 0 => 10
  | 15, 1 => 11
  | 15, 2 => 12
  | _, _ => 0

def faceIndices (i : Fin 16) : Finset (Fin 13) := {faceIndex i 0, faceIndex i 1, faceIndex i 2}

def face (i : Fin 16) : Finset LatticePoint := (faceIndices i).image lattice

def affine (i : Fin 13) (x : PlanePoint) : ℝ :=
  (heightValues i : ℝ) + ((lattice i).1 : ℝ) * x.1 + ((lattice i).2 : ℝ) * x.2

structure minimumAt (i : Fin 13) (x : PlanePoint) : Prop where
  le : ∀ j : Fin 13, affine i x ≤ affine j x

def activeIndex (x : PlanePoint) : Finset (Fin 13) := by
  classical
  exact Finset.univ.filter (fun i => minimumAt i x)

def affine_eq_tropical (i : Fin 13) (x : PlanePoint) :
    tropicalTerm height (lattice i) x = affine i x := by
  simp only [tropicalTerm, height, height_at_lattice, affine]

def minimum_values_equal {i j : Fin 13} {x : PlanePoint}
    (hi : minimumAt i x) (hj : minimumAt j x) : affine i x = affine j x :=
  le_antisymm (hi.le j) (hj.le i)

def lattice_injective : Function.Injective lattice := by decide +kernel

def face_subset (i : Fin 16) : face i ⊆ P := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
  exact lattice_mem j

def face_card : ∀ i : Fin 16, (face i).card = 3 := by decide +kernel

def face_area : ∀ i : Fin 16,
    (cross (lattice (faceIndex i 1) - lattice (faceIndex i 0))
      (lattice (faceIndex i 2) - lattice (faceIndex i 0))).natAbs = 1 := by decide +kernel

def face_as_triple (i : Fin 16) : face i =
    {lattice (faceIndex i 0), lattice (faceIndex i 1), lattice (faceIndex i 2)} := by
  simp [face, faceIndices]

def affineZ (i : Fin 13) (x : LatticePoint) : ℤ :=
  heightValues i + (lattice i).1 * x.1 + (lattice i).2 * x.2

def activeIndicesZ (x : LatticePoint) : Finset (Fin 13) :=
  Finset.univ.filter (fun i => ∀ j : Fin 13, affineZ i x ≤ affineZ j x)

def affine_toPlane (i : Fin 13) (x : LatticePoint) :
    affine i (toPlane x) = (affineZ i x : ℝ) := by
  simp [affine, affineZ, toPlane]

def activeIndex_toPlane (x : LatticePoint) :
    activeIndex (toPlane x) = activeIndicesZ x := by
  classical
  ext i
  constructor
  · intro h
    have hm : minimumAt i (toPlane x) := (Finset.mem_filter.mp h).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ i, ?_⟩
    intro j
    have hh := hm.le j
    rw [affine_toPlane, affine_toPlane] at hh
    exact_mod_cast hh
  · intro h
    have hm : ∀ j : Fin 13, affineZ i x ≤ affineZ j x :=
      (Finset.mem_filter.mp h).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ i, ?_⟩
    constructor
    intro j
    rw [affine_toPlane, affine_toPlane]
    exact_mod_cast hm j

def active_z_vertices : ∀ i : Fin 16,
    activeIndicesZ (vertexPositionZ i) = faceIndices i := by decide +kernel

def active_index_vertex (i : Fin 16) :
    activeIndex (vertexPosition i) = faceIndices i := by
  rw [vertexPosition, activeIndex_toPlane]
  exact active_z_vertices i


/-- Cramer's rule for three coincident affine forms. Coordinates stay integral
until we relate the scaled point to the plane. -/
def ux (i j : Fin 13) := (lattice j).1 - (lattice i).1
def uy (i j : Fin 13) := (lattice j).2 - (lattice i).2
def uh (i j : Fin 13) := heightValues i - heightValues j
def scaleD (i j k : Fin 13) := ux i j * uy i k - ux i k * uy i j
def scaledX (i j k : Fin 13) := uh i j * uy i k - uh i k * uy i j
def scaledY (i j k : Fin 13) := ux i j * uh i k - ux i k * uh i j

def vertexRow (i : Fin 13) : Prop :=
  ∀ j k : Fin 13, i < j → j < k →
    (scaleD i j k = 0 → scaledX i j k = 0 ∧ scaledY i j k = 0) →
    (∀ q : Fin 13, 0 ≤ scaleD i j k * (ux i q * scaledX i j k +
      uy i q * scaledY i j k - uh i q * scaleD i j k)) →
    ∃ v : Fin 16, scaleD i j k ≠ 0 ∧ scaledX i j k = scaleD i j k * (vertexPositionZ v).1 ∧
      scaledY i j k = scaleD i j k * (vertexPositionZ v).2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem vertexRows (i : Fin 13) : vertexRow i := by
  fin_cases i <;> unfold vertexRow <;> decide +kernel

lemma coincident {x : PlanePoint} {i j : Fin 13} (hi : minimumAt i x) (hj : minimumAt j x) :
    (ux i j : ℝ) * x.1 + (uy i j : ℝ) * x.2 = uh i j := by
  have h := minimum_values_equal hi hj
  unfold affine at h
  unfold ux uy uh
  push_cast
  linear_combination -h

def dispatch_increasing (x : PlanePoint) (i j k : Fin 13)
    (hij : i < j) (hjk : j < k)
    (hi : minimumAt i x) (hj : minimumAt j x) (hk : minimumAt k x) :
    ∃ v : Fin 16, x = vertexPosition v := by
  have hx : (scaleD i j k : ℝ) * x.1 = scaledX i j k := by
    unfold scaleD scaledX
    push_cast
    linear_combination (uy i k : ℝ) * coincident hi hj - (uy i j : ℝ) * coincident hi hk
  have hy : (scaleD i j k : ℝ) * x.2 = scaledY i j k := by
    unfold scaleD scaledY
    push_cast
    linear_combination (ux i j : ℝ) * coincident hi hk - (ux i k : ℝ) * coincident hi hj
  obtain ⟨v,hd,hv,hw⟩ := vertexRows i j k hij hjk (by
    intro h
    rw [h, Int.cast_zero, zero_mul] at hx hy
    exact_mod_cast And.intro hx.symm hy.symm) (by
    intro q
    have hp : 0 ≤ (ux i q : ℝ) * x.1 + (uy i q : ℝ) * x.2 - uh i q := by
      have h := hi.le q
      unfold affine at h
      unfold ux uy uh
      push_cast
      linarith only [h]
    have hn : 0 ≤ (scaleD i j k : ℝ) * ((ux i q : ℝ) * scaledX i j k +
        (uy i q : ℝ) * scaledY i j k - (uh i q : ℝ) * scaleD i j k) := by
      rw [← hx, ← hy]
      linarith only [mul_nonneg (sq_nonneg (scaleD i j k : ℝ)) hp]
    exact_mod_cast hn)
  have h : (scaleD i j k : ℝ) ≠ 0 := by exact_mod_cast hd
  refine ⟨v, Prod.ext (mul_left_cancel₀ h ?_) (mul_left_cancel₀ h ?_)⟩
  · rw [hx]
    simp only [vertexPosition, toPlane]
    exact_mod_cast hv
  · rw [hy]
    simp only [vertexPosition, toPlane]
    exact_mod_cast hw

def dispatch_distinct (x : PlanePoint) (i j k : Fin 13)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : minimumAt i x) (hj : minimumAt j x) (hk : minimumAt k x) :
    ∃ v : Fin 16, x = vertexPosition v := by
  by_cases hij' : i < j
  · by_cases hjk' : j < k
    · exact dispatch_increasing x i j k hij' hjk' hi hj hk
    · by_cases hik' : i < k
      · exact dispatch_increasing x i k j hik' (by omega) hi hk hj
      · exact dispatch_increasing x k i j (by omega) hij' hk hi hj
  · by_cases hik' : i < k
    · exact dispatch_increasing x j i k (by omega) hik' hj hi hk
    · by_cases hjk' : j < k
      · exact dispatch_increasing x j k i hjk' (by omega) hj hk hi
      · exact dispatch_increasing x k j i (by omega) (by omega) hk hj hi

end M3Tropical.Example


namespace M3Tropical.Example

open OMA.S_arxiv_2511_20805

def mem_active_lattice_iff (i : Fin 13) (x : PlanePoint) :
    lattice i ∈ active P height x ↔ minimumAt i x := by
  classical
  constructor
  · intro h
    have hmin := (Finset.mem_filter.mp h).2
    constructor
    intro j
    rw [← affine_eq_tropical i x, ← affine_eq_tropical j x]
    exact hmin (lattice j) (lattice_mem j)
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨lattice_mem i, ?_⟩
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    rw [affine_eq_tropical, affine_eq_tropical]
    exact h.le j

def active_eq_image (x : PlanePoint) :
    active P height x = (activeIndex x).image lattice := by
  classical
  ext p
  constructor
  · intro h
    have hp := (Finset.mem_filter.mp h).1
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, (mem_active_lattice_iff i x).mp h⟩, rfl⟩
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact (mem_active_lattice_iff i x).mpr (Finset.mem_filter.mp hi).2

def active_vertex (i : Fin 16) :
    active P height (vertexPosition i) = face i := by
  classical
  rw [active_eq_image, active_index_vertex]
  rfl

def exists_vertex_of_card (x : PlanePoint) (hcard : 3 ≤ (active P height x).card) :
    ∃ v : Fin 16, x = vertexPosition v := by
  classical
  rw [active_eq_image] at hcard
  have hle : ((activeIndex x).image lattice).card ≤ (activeIndex x).card :=
    Finset.card_image_le
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < (activeIndex x).card by omega)
  exact dispatch_distinct x i j k hij hik hjk
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2

def smooth_height : Smooth P height := by
  classical
  intro x hcard
  obtain ⟨i, rfl⟩ := exists_vertex_of_card x hcard
  refine ⟨lattice (faceIndex i 0), lattice_mem _, lattice (faceIndex i 1),
    lattice_mem _, lattice (faceIndex i 2), lattice_mem _, ?_, face_area i⟩
  exact (active_vertex i).trans (face_as_triple i)

def vertices_eq_faces :
    vertices P height = Finset.univ.image face := by
  classical
  ext triangle
  constructor
  · intro h
    obtain ⟨hsub, x, hx⟩ := Finset.mem_filter.mp h
    have hcard : triangle.card = 3 := (Finset.mem_powersetCard.mp hsub).2
    obtain ⟨i, hi⟩ := exists_vertex_of_card x (by rw [hx, hcard])
    subst x
    have heq : face i = triangle := (active_vertex i).symm.trans hx
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨face_subset i, face_card i⟩,
        ⟨vertexPosition i, active_vertex i⟩⟩

def vertexOf (i : Fin 16) : Vertex P height :=
  ⟨face i, by rw [vertices_eq_faces]; exact Finset.mem_image_of_mem face (Finset.mem_univ i)⟩

def face_injective : Function.Injective face := by decide +kernel

def vertexOf_injective : Function.Injective vertexOf := by
  classical
  intro i j h
  apply face_injective
  exact congrArg Subtype.val h

def vertexOf_surjective : Function.Surjective vertexOf := by
  classical
  intro v
  have hv : v.val ∈ Finset.univ.image face :=
    (Finset.ext_iff.mp vertices_eq_faces v.val).mp v.property
  obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hv
  exact ⟨i, Subtype.ext heq⟩

def vertexEquiv : Fin 16 ≃ Vertex P height :=
  Equiv.ofBijective vertexOf ⟨vertexOf_injective, vertexOf_surjective⟩

end M3Tropical.Example


namespace M3Tropical.Example

open OMA.S_arxiv_2511_20805
def face_minimum_unique (i : Fin 16) (x : PlanePoint)
    (h₀ : minimumAt (faceIndex i 0) x) (h₁ : minimumAt (faceIndex i 1) x)
    (h₂ : minimumAt (faceIndex i 2) x) : x = vertexPosition i := by
  have h : ∀ u : Fin 16, faceIndex u 0 < faceIndex u 1 ∧
      faceIndex u 1 < faceIndex u 2 := by decide +kernel
  have hu : ∀ u v : Fin 16, faceIndex u 0 ∈ faceIndices v →
      faceIndex u 1 ∈ faceIndices v → faceIndex u 2 ∈ faceIndices v → v = u := by decide +kernel
  obtain ⟨v,rfl⟩ := dispatch_increasing x _ _ _ (h i).1 (h i).2 h₀ h₁ h₂
  classical
  apply congrArg vertexPosition
  apply hu i v
  all_goals
    rw [← active_index_vertex]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩

def location_vertex (i : Fin 16) :
    location (vertexOf i) = vertexPosition i := by
  classical
  have hv : active P height (location (vertexOf i)) = face i := by
    exact Classical.choose_spec (Finset.mem_filter.mp (vertexOf i).property).2
  apply face_minimum_unique
  · apply (mem_active_lattice_iff _ _).mp
    rw [hv, face_as_triple]
    simp
  · apply (mem_active_lattice_iff _ _).mp
    rw [hv, face_as_triple]
    simp
  · apply (mem_active_lattice_iff _ _).mp
    rw [hv, face_as_triple]
    simp

end M3Tropical.Example


namespace M3Tropical.Example

def edgePair (m3Index0 : Fin 20) : Fin 16 × Fin 16 :=
  match m3Index0.val with
  | 0 => (1, 0)
  | 1 => (0, 3)
  | 2 => (2, 1)
  | 3 => (8, 1)
  | 4 => (9, 2)
  | 5 => (5, 3)
  | 6 => (5, 4)
  | 7 => (6, 4)
  | 8 => (11, 5)
  | 9 => (7, 6)
  | 10 => (7, 11)
  | 11 => (10, 8)
  | 12 => (8, 11)
  | 13 => (9, 10)
  | 14 => (12, 9)
  | 15 => (14, 10)
  | 16 => (13, 12)
  | 17 => (14, 12)
  | 18 => (15, 13)
  | 19 => (15, 14)
  | _ => (1, 0)

def edgeLengthN (m3Index0 : Fin 20) : ℕ :=
  match m3Index0.val with
  | 0 => 2
  | 1 => 2
  | 2 => 8
  | 3 => 2
  | 4 => 4
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 4
  | 10 => 8
  | 11 => 2
  | 12 => 6
  | 13 => 2
  | 14 => 2
  | 15 => 4
  | 16 => 2
  | 17 => 2
  | 18 => 6
  | 19 => 2
  | _ => 2

def graph : NatMetricData 16 20 where
  src := fun e => (edgePair e).1
  dst := fun e => (edgePair e).2
  length := edgeLengthN
  length_pos := by decide +kernel


end M3Tropical.Example


namespace M3Tropical.Example
open OMA.S_arxiv_2511_20805

def commonIndex (m3Index0 : Fin 20) (m3Index1 : Fin 2) : Fin 13 :=
  match m3Index0.val, m3Index1.val with
  | 0, 0 => 0
  | 0, 1 => 6
  | 1, 0 => 1
  | 1, 1 => 6
  | 2, 0 => 0
  | 2, 1 => 5
  | 3, 0 => 5
  | 3, 1 => 6
  | 4, 0 => 5
  | 4, 1 => 8
  | 5, 0 => 2
  | 5, 1 => 6
  | 6, 0 => 2
  | 6, 1 => 7
  | 7, 0 => 3
  | 7, 1 => 7
  | 8, 0 => 6
  | 8, 1 => 7
  | 9, 0 => 4
  | 9, 1 => 7
  | 10, 0 => 7
  | 10, 1 => 10
  | 11, 0 => 5
  | 11, 1 => 10
  | 12, 0 => 6
  | 12, 1 => 10
  | 13, 0 => 5
  | 13, 1 => 9
  | 14, 0 => 8
  | 14, 1 => 9
  | 15, 0 => 9
  | 15, 1 => 10
  | 16, 0 => 8
  | 16, 1 => 11
  | 17, 0 => 9
  | 17, 1 => 11
  | 18, 0 => 11
  | 18, 1 => 12
  | 19, 0 => 10
  | 19, 1 => 11
  | _, _ => 0

def validPair (i j : Fin 16) : Prop :=
  ((vertexPositionZ i).1 < (vertexPositionZ j).1 ∨
    ((vertexPositionZ i).1 = (vertexPositionZ j).1 ∧
      (vertexPositionZ i).2 < (vertexPositionZ j).2)) ∧
    (face i ∩ face j).card = 2

def valid_pairs : ∀ i j, validPair i j ↔
    ∃ e : Fin 20, edgePair e = (i, j) := by
  unfold validPair
  decide +kernel

def edgePair_injective : Function.Injective edgePair := by decide +kernel

def bounded_iff_valid (i j : Fin 16) :
    BoundedEdge (vertexOf i, vertexOf j) ↔ validPair i j := by
  unfold BoundedEdge validPair LexLess
  simp only [location_vertex]
  dsimp [vertexOf, vertexPosition, toPlane]
  norm_cast

def edgeOf (e : Fin 20) : Edge P height :=
  ⟨(vertexOf (edgePair e).1, vertexOf (edgePair e).2),
    (bounded_iff_valid _ _).mpr ((valid_pairs _ _).mpr ⟨e, rfl⟩)⟩

def edgeOf_injective : Function.Injective edgeOf := by
  intro i j h
  apply edgePair_injective
  have hpair := congrArg Subtype.val h
  apply Prod.ext
  · exact vertexOf_injective (congrArg Prod.fst hpair)
  · exact vertexOf_injective (congrArg Prod.snd hpair)

def edgeOf_surjective : Function.Surjective edgeOf := by
  intro e
  obtain ⟨i, hi⟩ := vertexOf_surjective e.val.1
  obtain ⟨j, hj⟩ := vertexOf_surjective e.val.2
  have he : BoundedEdge (vertexOf i, vertexOf j) := by
    simpa only [hi, hj] using e.property
  obtain ⟨k, hk⟩ := (valid_pairs i j).mp ((bounded_iff_valid i j).mp he)
  refine ⟨k, Subtype.ext ?_⟩
  dsimp [edgeOf]
  rw [hk]
  exact Prod.ext hi hj

def edgeEquiv : Fin 20 ≃ Edge P height :=
  Equiv.ofBijective edgeOf ⟨edgeOf_injective, edgeOf_surjective⟩

def edge_common : ∀ e : Fin 20,
    face (edgePair e).1 ∩ face (edgePair e).2 =
      {lattice (commonIndex e 0), lattice (commonIndex e 1)} := by decide +kernel

def common_distinct : ∀ e : Fin 20,
    lattice (commonIndex e 0) ≠ lattice (commonIndex e 1) := by decide +kernel

def length_from_two (e : Edge P height) (a b : LatticePoint)
    (hab : a ≠ b) (hcommon : e.val.1.val ∩ e.val.2.val = {a, b}) :
    edgeLength e =
      max |(location e.val.1).1 - (location e.val.2).1|
        |(location e.val.1).2 - (location e.val.2).2| /
      max |(a.1 : ℝ) - (b.1 : ℝ)| |(a.2 : ℝ) - (b.2 : ℝ)| := by
  classical
  let f : Fin 2 ≃ {p // p ∈ e.val.1.val ∩ e.val.2.val} :=
    (Fintype.equivFinOfCardEq (by simpa using e.property.2)).symm
  change max |(location e.val.1).1 - (location e.val.2).1|
      |(location e.val.1).2 - (location e.val.2).2| /
      max |(((f 0).val).1 : ℝ) - (((f 1).val).1 : ℝ)|
        |(((f 0).val).2 : ℝ) - (((f 1).val).2 : ℝ)| = _
  have h₀' : (f 0).val ∈ ({a, b} : Finset LatticePoint) :=
    (Finset.ext_iff.mp hcommon (f 0).val).mp (f 0).property
  have h₁' : (f 1).val ∈ ({a, b} : Finset LatticePoint) :=
    (Finset.ext_iff.mp hcommon (f 1).val).mp (f 1).property
  have h₀ : (f 0).val = a ∨ (f 0).val = b := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h₀'
  have h₁ : (f 1).val = a ∨ (f 1).val = b := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h₁'

  have hne : (f 0).val ≠ (f 1).val := by
    intro h
    have heq : (0 : Fin 2) = 1 := f.injective (Subtype.ext h)
    exact (by decide +kernel : (0 : Fin 2) ≠ 1) heq
  rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁
  · exact False.elim (hne (h₀.trans h₁.symm))
  · rw [h₀, h₁]
  · rw [h₀, h₁, abs_sub_comm (b.1 : ℝ) (a.1 : ℝ),
      abs_sub_comm (b.2 : ℝ) (a.2 : ℝ)]
  · exact False.elim (hne (h₀.trans h₁.symm))

def edgeNumerZ (e : Fin 20) : ℤ :=
  max |(vertexPositionZ (edgePair e).1).1 - (vertexPositionZ (edgePair e).2).1|
    |(vertexPositionZ (edgePair e).1).2 - (vertexPositionZ (edgePair e).2).2|

def edgeDenomZ (e : Fin 20) : ℤ :=
  max |(lattice (commonIndex e 0)).1 - (lattice (commonIndex e 1)).1|
    |(lattice (commonIndex e 0)).2 - (lattice (commonIndex e 1)).2|

def edge_length_integer : ∀ e : Fin 20,
    0 < edgeDenomZ e ∧ edgeNumerZ e = (edgeLengthN e : ℤ) * edgeDenomZ e := by
  decide +kernel

def edge_length (e : Fin 20) : edgeLength (edgeOf e) = (graph.length e : ℝ) := by
  rw [length_from_two (edgeOf e) _ _ (common_distinct e) (edge_common e)]
  change max |(location (vertexOf (edgePair e).1)).1 -
      (location (vertexOf (edgePair e).2)).1|
      |(location (vertexOf (edgePair e).1)).2 -
      (location (vertexOf (edgePair e).2)).2| / _ = _
  simp only [location_vertex]
  change max |((vertexPositionZ (edgePair e).1).1 : ℝ) -
      ((vertexPositionZ (edgePair e).2).1 : ℝ)|
      |((vertexPositionZ (edgePair e).1).2 : ℝ) -
      ((vertexPositionZ (edgePair e).2).2 : ℝ)| /
    max |((lattice (commonIndex e 0)).1 : ℝ) -
      ((lattice (commonIndex e 1)).1 : ℝ)|
      |((lattice (commonIndex e 0)).2 : ℝ) -
      ((lattice (commonIndex e 1)).2 : ℝ)| = (edgeLengthN e : ℝ)
  have hz := edge_length_integer e
  dsimp only [edgeNumerZ, edgeDenomZ] at hz
  have hpos : (0 : ℝ) <
      max |((lattice (commonIndex e 0)).1 : ℝ) -
        ((lattice (commonIndex e 1)).1 : ℝ)|
        |((lattice (commonIndex e 0)).2 : ℝ) -
        ((lattice (commonIndex e 1)).2 : ℝ)| := by
    exact_mod_cast hz.1
  apply (div_eq_iff (ne_of_gt hpos)).mpr
  exact_mod_cast hz.2

end M3Tropical.Example


namespace M3Tropical.Example

def nodeOffsets (i : Fin 20) : ℕ :=
  (0xf78df6cf2c6cae48607de75a652450 >>> (6 * i.val)) % 64

def segmentOffsets (i : Fin 20) : ℕ :=
  (0x80e9c3664c17284c78d182c5090e1810100 >>> (7 * i.val)) % 128

def nodeNumber : GridNode graph → Fin 62
  | Sum.inl v => ⟨v.val, by omega⟩
  | Sum.inr ⟨e, j⟩ => ⟨(nodeOffsets e + j.val) % 62, Nat.mod_lt _ (by norm_num)⟩

def segmentNumber (s : GridSegment graph) : Fin 66 :=
  ⟨(segmentOffsets s.1 + s.2.val) % 66, Nat.mod_lt _ (by norm_num)⟩

-- Eight rows of 62 signed entries. Store each value plus one in a four-bit digit.
def potentialTable (i : Fin 8) (j : Fin 62) : ℤ :=
  Int.ofNat ((0x4210125487668dddddbdddddddddddddd777dcba9877dd3535d97dddddd7dd11111101432249999979999999999999933398765433991111953999999399777777777777723456711111111110112777777777774677771777111137753333333343334999997999999999999990129876543299333395399999919911111111111111111111111111111111111101111111111111111111111111333333334333499999799999999999999112987654329933339539999991994211125487668dddddbdddddddddddddd777dcba9877dd3535d97dddddd7ddfffffffffffffabcdef8765432432968afffffffffffceffff9fff1597bffd >>> (4 * (i.val * 62 + j.val))) % 16) - 1

def potential (i : Fin 8) (v : GridNode graph) : ℤ :=
  potentialTable i (nodeNumber v)

def chips (v : GridNode graph) : ℤ :=
  if v = Sum.inl 1 then 1 else if v = Sum.inl 8 then 2 else 0

def nodeWitnessTable (i : Fin 62) : Fin 8 :=
  ⟨(0x93c9c49248000200000005004499249280249048000080 >>> (3 * i.val)) % 8, Nat.mod_lt _ (by decide)⟩

def segmentWitnessTable (i : Fin 66) : Fin 8 :=
  ⟨(0x927f27624924924000024000000002d00002449b249252000 >>> (3 * i.val)) % 8, Nat.mod_lt _ (by decide)⟩

def nodeWitness (v : GridNode graph) : Fin 8 := nodeWitnessTable (nodeNumber v)
def segmentWitness (s : GridSegment graph) : Fin 8 := segmentWitnessTable (segmentNumber s)

set_option maxHeartbeats 1000000 in
def chips_nonneg : ∀ v, 0 ≤ chips v := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def potential_slopes (i : Fin 8) :
    ∀ (e : Fin 20) (j : Fin (graph.length e)),
      let δ := potential i (gridSegmentNode graph e j.succ) -
        potential i (gridSegmentNode graph e j.castSucc)
      δ = 0 ∨ δ = 1 ∨ δ = -1 ∨ δ = 2 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def potential_effective (i : Fin 8) :
    ∀ v : GridNode graph, 0 ≤ chips v +
      (meshClipData graph (potential i)).baseDivisor v := by
  change ∀ v : GridNode graph, 0 ≤ chips v + meshIntegerBase graph (potential i) v
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def segment_covered (s : GridSegment graph) :
    gridDelta graph (potential (segmentWitness s)) s ≠ 0 := by
  rcases s with ⟨e, j⟩
  fin_cases e <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def node_covered (v : GridNode graph) :
    1 ≤ chips v + (meshClipData graph (potential (nodeWitness v))).incoming v := by
  rcases v with v | ⟨e, j⟩
  · fin_cases v <;> decide +kernel
  · fin_cases e <;> fin_cases j <;> decide +kernel

end M3Tropical.Example


namespace M3Tropical.Example
open OMA.S_arxiv_2511_20805

def pointEquiv : MetricPoint 16 20 ≃ CurvePoint P height :=
  Equiv.sumCongr vertexEquiv (Equiv.prodCongr edgeEquiv (Equiv.refl _))

def pointEquiv_vertex (v : Fin 16) :
    pointEquiv (Sum.inl v) = Sum.inl (vertexOf v) := rfl

def pointEquiv_interior (e : Fin 20) (t : Set.Ioo (0 : ℝ) 1) :
    pointEquiv (Sum.inr (e, t)) = Sum.inr (edgeOf e, t) := rfl

def pointEquiv_on (e : Fin 20) (t : Set.Icc (0 : ℝ) 1) :
    pointEquiv (metricPointOn graph.realData e t) = pointOn (edgeOf e) t := by
  classical
  unfold metricPointOn pointOn
  split_ifs <;> rfl

def outgoing_slope_transport (f : MetricPoint 16 20 → ℝ)
    (p : MetricPoint 16 20) (e : Fin 20) (forward : Bool) (slope : ℤ)
    (h : MetricSlope graph.realData f p e forward slope) :
    HasOutgoingSlope (fun q => f (pointEquiv.symm q))
      (pointEquiv p) (edgeOf e) forward slope := by
  have hpoint (t : Set.Icc (0 : ℝ) 1) :
      pointOn (edgeOf e) t = pointEquiv p ↔ metricPointOn graph.realData e t = p := by
    rw [← pointEquiv_on, pointEquiv.injective.eq_iff]
  rcases h with h | ⟨t, ht, hdir, ε, hε, hlocal⟩
  · exact Or.inl ⟨by simpa only [hpoint, HasDirection, directionAvailable] using h.1, h.2⟩
  · refine Or.inr ⟨t, (hpoint t).mpr ht, hdir, ε, hε, ?_⟩
    intro q h₀ h₁
    have hh := hlocal q h₀ h₁
    simpa only [← pointEquiv_on, Equiv.symm_apply_apply, edge_length,
      NatMetricData.realData, parameterDistance, paramDistance] using hh

def principal_transport (D : MetricPoint 16 20 →₀ ℤ)
    (h : MetricPrincipal graph.realData D) :
    Principal (Finsupp.equivMapDomain pointEquiv D) := by
  classical
  obtain ⟨f, hf⟩ := h
  refine ⟨fun p => f (pointEquiv.symm p), ?_⟩
  intro p
  obtain ⟨q, rfl⟩ := pointEquiv.surjective p
  obtain ⟨s, hs, hsum⟩ := hf q
  refine ⟨fun d => s (edgeEquiv.symm d.1, d.2), ?_, ?_⟩
  · intro d
    obtain ⟨e, he⟩ := edgeEquiv.surjective d.1
    have ht := outgoing_slope_transport f q e d.2 (s (e, d.2)) (hs (e, d.2))
    have hback : edgeEquiv.symm d.1 = e := by
      rw [← he, Equiv.symm_apply_apply]
    change HasOutgoingSlope (fun p => f (pointEquiv.symm p))
      (pointEquiv q) d.1 d.2 (s (edgeEquiv.symm d.1, d.2))
    rw [hback]
    have heOf : edgeOf e = d.1 := he
    rw [← heOf]
    exact ht
  · rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply, hsum]
    symm
    have hh := Equiv.sum_comp (Equiv.prodCongr edgeEquiv (Equiv.refl Bool)).symm s
    change (∑ x : Edge P height × Bool, s (edgeEquiv.symm x.1, x.2)) =
      ∑ x : Fin 20 × Bool, s x at hh
    exact hh

def rank_transport (D : MetricPoint 16 20 →₀ ℤ)
    (h : MetricPositiveRank graph.realData D) :
    HasPositiveRank (Finsupp.equivMapDomain pointEquiv D) := by
  classical
  intro p
  obtain ⟨q, rfl⟩ := pointEquiv.surjective p
  obtain ⟨E, hE, hprincipal⟩ := h q
  refine ⟨Finsupp.equivMapDomain pointEquiv E, ?_, ?_⟩
  · intro r
    exact hE (pointEquiv.symm r)
  · have heq : Finsupp.equivMapDomain pointEquiv
        (D - Finsupp.single q 1 - E) =
        Finsupp.equivMapDomain pointEquiv D - Finsupp.single (pointEquiv q) 1 -
          Finsupp.equivMapDomain pointEquiv E := by
      ext r
      simp only [Finsupp.equivMapDomain_apply, Finsupp.sub_apply,
        Finsupp.single_apply, Equiv.eq_symm_apply]
    rw [← heq]
    exact principal_transport _ hprincipal

end M3Tropical.Example


namespace M3Tropical.Example
open OMA.S_arxiv_2511_20805

def modelDivisor : MetricPoint 16 20 →₀ ℤ := nodeDivisor (gridNodePoint graph) chips

def model_rank : MetricPositiveRank graph.realData modelDivisor := by
  apply mesh_positive_rank graph potential chips chips_nonneg potential_slopes potential_effective
  · intro v
    exact ⟨nodeWitness v, node_covered v⟩
  · intro s
    exact ⟨segmentWitness s, segment_covered s⟩

def model_divisor_eq :
    modelDivisor = Finsupp.single (Sum.inl (1 : Fin 16)) 1 +
      Finsupp.single (Sum.inl (8 : Fin 16)) 2 := by
  classical
  have hchips : chips = fun v : GridNode graph =>
      (if v = Sum.inl 1 then 1 else 0) +
      (if v = Sum.inl 8 then 2 else 0) := by
    funext v
    dsimp [chips]
    split_ifs <;> simp_all
  ext p
  change nodeDivisor (gridNodePoint graph) chips p = _
  by_cases hp : ∃ v, gridNodePoint graph v = p
  · obtain ⟨v, rfl⟩ := hp
    rw [nodeDivisor_apply_node _ (gridNodePoint_injective graph)]
    have h₁ : (Sum.inl (1 : Fin 16) : MetricPoint 16 20) = gridNodePoint graph v ↔
        (Sum.inl 1 : GridNode graph) = v := by
      constructor
      · intro h
        apply gridNodePoint_injective graph
        exact h
      · rintro rfl
        rfl
    have h₈ : (Sum.inl (8 : Fin 16) : MetricPoint 16 20) = gridNodePoint graph v ↔
        (Sum.inl 8 : GridNode graph) = v := by
      constructor
      · intro h
        apply gridNodePoint_injective graph
        exact h
      · rintro rfl
        rfl
    rw [hchips]
    simp only [Finsupp.add_apply, Finsupp.single_apply, h₁, h₈]
    simp only [eq_comm]
  · have hoff : ∀ v, gridNodePoint graph v ≠ p := by
      intro v hv
      exact hp ⟨v, hv⟩
    rw [nodeDivisor_apply_off _ _ _ hoff]
    have h₁ : (Sum.inl (1 : Fin 16) : MetricPoint 16 20) ≠ p := hoff (Sum.inl 1)
    have h₈ : (Sum.inl (8 : Fin 16) : MetricPoint 16 20) ≠ p := hoff (Sum.inl 8)
    simp [Finsupp.single_apply, h₁, h₈]

def counterDivisor : Divisor P height := Finsupp.equivMapDomain pointEquiv modelDivisor

def counter_divisor_eq :
    counterDivisor = Finsupp.single (Sum.inl (vertexOf 1)) 1 +
      Finsupp.single (Sum.inl (vertexOf 8)) 2 := by
  classical
  ext p
  rw [counterDivisor, model_divisor_eq]
  simp only [Finsupp.equivMapDomain_apply, Finsupp.add_apply,
    Finsupp.single_apply, Equiv.eq_symm_apply, pointEquiv_vertex]

def counter_effective (p : CurvePoint P height) : 0 ≤ counterDivisor p := by
  classical
  rw [counter_divisor_eq]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> norm_num

def counter_degree : counterDivisor.sum (fun _ a => a) = (3 : ℤ) := by
  classical
  rw [counter_divisor_eq, Finsupp.sum_add_index]
  · simp
  · intro p hp
    rfl
  · intro p hp a b
    rfl

def counter_rank : HasPositiveRank counterDivisor := rank_transport modelDivisor model_rank

def root_false : ¬ (∀ (Q : Finset LatticePoint) (h : LatticePoint → ℝ),
    FullLatticePolygon Q → Smooth Q h →
      ∃ d : ℕ, ExpectedGonality Q d ∧ IsGonality Q h d) := by
  intro h
  obtain ⟨d, hexp, hgon⟩ := h P height full_polygon smooth_height
  have hd : d = 4 := expected_unique d hexp
  subst d
  have hthree : (3 : ℕ) ∈
      {r : ℕ | ∃ D : Divisor P height, (∀ p, 0 ≤ D p) ∧
        D.sum (fun _ a => a) = (r : ℤ) ∧ HasPositiveRank D} :=
    ⟨counterDivisor, counter_effective, counter_degree, counter_rank⟩
  have hle := hgon.2 hthree
  omega

end M3Tropical.Example

open OMA.S_arxiv_2511_20805 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2511_20805.main) := M3Tropical.Example.root_false

end
