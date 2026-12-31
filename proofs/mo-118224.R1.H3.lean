import OMAReductions.R_mo_118224_R1
import Mathlib

-- Credit: @Qwert-ly
-- Preserves upstream credits: @Toolbloxindex (statement), @kumagi (reduction)
-- Source: https://mathoverflow.net/questions/118224 (aglearner, 2013-01-06; CC BY-SA).
-- Credit: @Toolbloxindex
-- Source: aglearner, MathOverflow 118224 (CC BY-SA), including F. Voloch's
-- comment of January 6, 2013. See also Bogomolov and Tschinkel,
-- Unramified correspondences, introduction.
-- Credit: @kumagi

open OMA.S_mo_118224 OMA.R_mo_118224_R1 Filter Set
open scoped Manifold ContDiff Topology

noncomputable section
open Classical
namespace OMA.DoubleLine

variable {M N : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
  [TopologicalSpace N] [ChartedSpace ℂ N]

abbrev Hol (f : M → N) (x : M) := ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f x

-- A parameter has a holomorphic inverse as a germ. This lets the local
-- arguments use ordinary one-variable derivatives, even on an abstract curve.
structure Parameter (u : M → ℂ) (x : M) : Prop where
  hol : Hol u x
  inverse : ∃ v : ℂ → M, Hol v (u x) ∧
    (∀ᶠ y in 𝓝 x, v (u y) = y) ∧ ∀ᶠ z in 𝓝 (u x), u (v z) = z

lemma Parameter.inj {u : M → ℂ} {x : M} (h : Parameter u x) :
    ∃ s ∈ 𝓝 x, InjOn u s := by
  obtain ⟨v, -, hv, -⟩ := h.inverse
  exact ⟨{y | v (u y) = y}, hv, (show LeftInvOn v u {y | v (u y) = y} from fun _ hy => hy).injOn⟩

lemma Parameter.map_eq {u : M → ℂ} {x : M} (h : Parameter u x) :
    map u (𝓝 x) = 𝓝 (u x) := by
  obtain ⟨v, hv, hl, hr⟩ := h.inverse
  have t := hv.continuousAt.tendsto
  rw [hl.self_of_nhds] at t
  refine le_antisymm h.hol.continuousAt ?_
  have a := map_mono (m := u) t
  rwa [map_map, map_congr (show u ∘ v =ᶠ[𝓝 (u x)] id from hr), map_id] at a

lemma Parameter.comp {u : M → ℂ} {v : ℂ → ℂ} {x : M}
    (hv : Parameter v (u x)) (hu : Parameter u x) : Parameter (v ∘ u) x := by
  obtain ⟨a, ha, al, ar⟩ := hu.inverse
  obtain ⟨b, hb, bl, br⟩ := hv.inverse
  have hb' := hb.continuousAt.tendsto
  rw [bl.self_of_nhds] at hb'
  refine ⟨hv.hol.comp x hu.hol, a ∘ b, ?_, ?_, ?_⟩
  · exact (show Hol a (b (v (u x))) by rwa [bl.self_of_nhds]).comp _ hb
  · filter_upwards [al, hu.hol.continuousAt.eventually bl] with y hy h
    simp only [Function.comp_apply, h, hy]
  · filter_upwards [br, hb'.eventually ar] with z hz h
    simp only [Function.comp_apply, h, hz]

lemma hol_iff {f : ℂ → ℂ} {x : ℂ} : Hol f x ↔ AnalyticAt ℂ f x :=
  contMDiffAt_iff_contDiffAt.trans ⟨ContDiffAt.analyticAt, fun h => h.contDiffAt⟩

lemma parameter_of_deriv {f : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hd : deriv f x ≠ 0) : Parameter f x :=
  ⟨hol_iff.mpr hf, hf.hasStrictDerivAt.localInverse _ _ _ hd,
    hol_iff.mpr (hf.analyticAt_localInverse hd),
    hf.hasStrictDerivAt.eventually_left_inverse hd,
    hf.hasStrictDerivAt.eventually_right_inverse hd⟩

lemma power_parameter {n : ℕ} (hn : 0 < n) {a : ℂ} (ha : a ≠ 0) :
    Parameter (fun z : ℂ => z ^ n) a := by
  refine parameter_of_deriv (f := fun z : ℂ => z ^ n) (analyticAt_id.pow n) ?_
  rw [((hasDerivAt_id' a).fun_pow n).deriv]
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ ha)) one_ne_zero

lemma root_unit {n : ℕ} (hn : 0 < n) {g : ℂ → ℂ} {a : ℂ}
    (hg : AnalyticAt ℂ g a) (ha : g a ≠ 0) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r a ∧ r a ≠ 0 ∧ ∀ᶠ z in 𝓝 a, r z ^ n = g z := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (g a) hn
  have ne : b ≠ 0 := by
    rintro rfl
    exact ha (hb.symm.trans (zero_pow hn.ne'))
  obtain ⟨v, hv, hl, hr⟩ := (power_parameter hn ne).inverse
  change Hol v (b ^ n) at hv
  change ∀ᶠ z in 𝓝 (b ^ n), v z ^ n = z at hr
  rw [hb] at hv hr
  refine ⟨v ∘ g, (hol_iff.mp hv).comp hg, ?_, hg.continuousAt.eventually hr⟩
  have e : v (b ^ n) = b := hl.self_of_nhds
  rwa [Function.comp_apply, ← hb, e]

lemma analytic_power {g : ℂ → ℂ} {a : ℂ} (hg : AnalyticAt ℂ g a)
    (hnc : ¬ ∀ᶠ z in 𝓝 a, g z = g a) :
    ∃ (n : ℕ) (u : ℂ → ℂ), 0 < n ∧ Parameter u a ∧ u a = 0 ∧
      ∀ᶠ z in 𝓝 a, g z = g a + u z ^ n := by
  have h : AnalyticAt ℂ (fun z => g z - g a) a := hg.sub (analyticAt_const (v := g a))
  obtain ⟨n, r, hr, ne, eq⟩ := h.exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (fun he => hnc (he.mono fun _ hz => sub_eq_zero.mp hz))
  have pos : 0 < n := Nat.pos_of_ne_zero (by
    intro e
    have h0 := eq.self_of_nhds
    simp [e, Ne.symm ne] at h0)
  obtain ⟨w, hw, nw, ew⟩ := root_unit pos hr ne
  refine ⟨n, fun z => (z - a) * w z, pos, ?_, by simp, ?_⟩
  · refine parameter_of_deriv (f := fun z : ℂ => (z - a) * w z)
      ((analyticAt_id.sub (analyticAt_const (v := a))).mul hw) ?_
    rw [(((hasDerivAt_id' a).sub_const a).fun_mul hw.differentiableAt.hasDerivAt).deriv]
    simpa using nw
  · filter_upwards [eq, ew] with z hz he
    rw [mul_pow, he, add_comm]
    exact sub_eq_iff_eq_add.mp hz

variable [IsManifold 𝓘(ℂ, ℂ) ω M] [IsManifold 𝓘(ℂ, ℂ) ω N]

lemma chart_parameter (x : M) : Parameter (chartAt ℂ x) x := by
  let e := chartAt ℂ x
  refine ⟨(contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := x)).contMDiffAt
    (chart_source_mem_nhds ℂ x), e.symm, ?_, ?_, ?_⟩
  · exact (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := x)).contMDiffAt
      (chart_target_mem_nhds ℂ x)
  · exact (eventually_mem_set.mpr (chart_source_mem_nhds ℂ x)).mono fun _ h => e.left_inv h
  · exact (eventually_mem_set.mpr (chart_target_mem_nhds ℂ x)).mono fun _ h => e.right_inv h

lemma local_power {f : M → ℂ} {x : M} (hf : Hol f x)
    (hnc : ¬ ∀ᶠ y in 𝓝 x, f y = f x) :
    ∃ (n : ℕ) (u : M → ℂ), 0 < n ∧ Parameter u x ∧ u x = 0 ∧
      ∀ᶠ y in 𝓝 x, f y = f x + u y ^ n := by
  let e := chartAt ℂ x
  have he : Parameter e x := chart_parameter x
  obtain ⟨v, hv, hl, -⟩ := he.inverse
  have h0 : v (e x) = x := hl.self_of_nhds
  have ha := hol_iff.mp ((show Hol f (v (e x)) by rwa [h0]).comp _ hv)
  have nc : ¬ ∀ᶠ z in 𝓝 (e x), (f ∘ v) z = (f ∘ v) (e x) := by
    intro t
    apply hnc
    filter_upwards [hl, he.hol.continuousAt.eventually t] with y hy h
    simpa only [Function.comp_apply, h0, hy] using h
  obtain ⟨n, w, hn, hw, hw0, eq⟩ := analytic_power ha nc
  refine ⟨n, w ∘ e, hn, hw.comp he, hw0, ?_⟩
  filter_upwards [hl, he.hol.continuousAt.eventually eq] with y hy h
  simpa only [Function.comp_apply, h0, hy] using h


-- Multiply a sufficiently small nonzero parameter by all the roots of unity.
-- This counts distinct points of a nearby fiber in any prescribed neighborhood.
omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
lemma count_near {u : M → ℂ} {x : M} (hu : Parameter u x) (h0 : u x = 0)
    {n : ℕ} (hn : 0 < n) {s : Set M} (hs : s ∈ 𝓝 x) :
    ∃ p : Fin n → M, Function.Injective p ∧ (∀ i, p i ∈ s) ∧
      ∃ c : ℂ, ∀ i, u (p i) ^ n = c := by
  obtain ⟨v, hv, hl, hr⟩ := hu.inverse
  have ht := hv.continuousAt.tendsto
  rw [hl.self_of_nhds, h0] at ht
  rw [h0] at hr
  let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hz : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have h : ∀ᶠ z : ℂ in 𝓝 0, ∀ i : Fin n,
      v (ζ ^ i.val * z) ∈ s ∧ u (v (ζ ^ i.val * z)) = ζ ^ i.val * z := by
    refine eventually_all.mpr fun i => ?_
    have hm : Tendsto (fun z : ℂ => ζ ^ i.val * z) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero, id_eq] using (tendsto_const_nhds (x := ζ ^ i.val)).mul
        (tendsto_id (x := 𝓝 (0 : ℂ)))
    exact hm.eventually ((ht.eventually (eventually_mem_set.mpr hs)).and hr)
  obtain ⟨z, hp, ne⟩ := ((h.filter_mono
    (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))).and self_mem_nhdsWithin).exists
  refine ⟨fun i => v (ζ ^ i.val * z), ?_, fun i => (hp i).1, z ^ n, ?_⟩
  · intro i j e
    have he := congrArg u e
    change u (v (ζ ^ i.val * z)) = u (v (ζ ^ j.val * z)) at he
    rw [(hp i).2, (hp j).2] at he
    exact Fin.ext (hz.pow_inj i.isLt j.isLt (mul_right_cancel₀ (show z ≠ 0 from ne) he))
  · intro i
    rw [(hp i).2, mul_pow, pow_right_comm, hz.pow_eq_one, one_pow, one_mul]

omit [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N] in
omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
lemma bound_local {u : M → ℂ} {x : M} (hu : Parameter u x) (h0 : u x = 0)
    {n : ℕ} (hn : 0 < n) {s : Set M} (hs : s ∈ 𝓝 x)
    {f : M → N} {d : ℕ} (hfin : ∀ y, (f ⁻¹' {y}).Finite)
    (hd : ∀ y, (f ⁻¹' {y}).ncard ≤ d)
    (he : ∀ y ∈ s, ∀ z ∈ s, u y ^ n = u z ^ n → f y = f z) : n ≤ d := by
  obtain ⟨p, hi, hps, c, hc⟩ := count_near hu h0 hn hs
  let j : Fin n := ⟨0, hn⟩
  have sub : range p ⊆ f ⁻¹' {f (p j)} := by
    rintro _ ⟨i, rfl⟩
    exact he _ (hps i) _ (hps j) ((hc i).trans (hc j).symm)
  have h := (ncard_le_ncard sub (hfin _)).trans (hd _)
  simpa only [ncard_range_of_injective hi, Nat.card_fin] using h

omit [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [IsManifold 𝓘(ℂ, ℂ) ω N] in
lemma not_constant {f : M → N} (ho : IsOpenMap f) (x : M)
    {v : N → ℂ} (hv : Parameter v (f x)) :
    ¬ ∀ᶠ y in 𝓝 x, (v ∘ f) y = (v ∘ f) x := by
  intro h
  have t : ∀ᶠ z in 𝓝 (v (f x)), z = v (f x) := by
    rw [← hv.map_eq, eventually_map]
    exact (show ∀ᶠ y in map f (𝓝 x), v y = v (f x) from
      eventually_map.mpr h).filter_mono (ho.nhds_le x)
  obtain ⟨z, hz, ne⟩ := ((t.filter_mono
    (nhdsWithin_le_nhds (s := {v (f x)}ᶜ))).and self_mem_nhdsWithin).exists
  exact ne hz

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [IsManifold 𝓘(ℂ, ℂ) ω N] in
lemma simple_inverse {f : M → N} {x : M} {v : N → ℂ} (hv : Parameter v (f x))
    {u : M → ℂ} (hu : Parameter u x) (h0 : u x = 0)
    (he : ∀ᶠ y in 𝓝 x, v (f y) = v (f x) + u y)
    {j : N → M} (hj : ContinuousAt j (f x)) (hleft : j (f x) = x)
    (hright : ∀ᶠ y in 𝓝 (f x), f (j y) = y) : Hol j (f x) := by
  obtain ⟨w, hw, hl, -⟩ := hu.inverse
  have ht := hj.tendsto
  rw [hleft] at ht
  let a := fun z : ℂ => z - v (f x)
  have ha : Hol a (v (f x)) := hol_iff.mpr (analyticAt_id.sub analyticAt_const)
  have hw' : Hol w (a (v (f x))) := by simpa [a, h0] using hw
  refine ((hw'.comp _ ha).comp _ hv.hol).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually hl, ht.eventually he, hright] with z hz e h
  rw [h] at e
  simp only [Function.comp_apply, a, e, add_sub_cancel_left, hz]

lemma inverse_of_injective {f : M → N} (hf : ∀ x, Hol f x)
    (ho : IsOpenMap f) (hs : Function.Surjective f) (hi : Function.Injective f) :
    ∃ j : N → M, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω j ∧ Function.Surjective j := by
  let e := Equiv.ofBijective f ⟨hi, hs⟩
  have hc : Continuous e.symm := by
    rw [continuous_def]
    intro s h
    rw [show e.symm ⁻¹' s = f '' s from by
      ext y
      constructor
      · exact fun hy => ⟨e.symm y, hy, e.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩
        exact (show e.symm (e x) ∈ s by rwa [e.symm_apply_apply])]
    exact ho s h
  refine ⟨e.symm, ?_, e.symm.surjective⟩
  intro y
  obtain ⟨x, rfl⟩ := hs y
  let v := chartAt ℂ (f x)
  have hv : Parameter v (f x) := chart_parameter _
  obtain ⟨n, u, hn, hu, h0, he⟩ :=
    local_power (hv.hol.comp _ (hf x)) (not_constant ho x hv)
  obtain ⟨s, hs', hin⟩ := hv.inj
  have ht : f ⁻¹' s ∈ 𝓝 x := (hf x).continuousAt hs'
  have hsub (b : N) : (f ⁻¹' {b}).Subsingleton :=
    fun x ha y hb => hi ((show f x = b from ha).trans (show f y = b from hb).symm)
  have le : n ≤ 1 := by
    apply bound_local (f := f) hu h0 hn (inter_mem ht he) (fun b => (hsub b).finite)
      (fun b => (ncard_le_one (hsub b).finite).mpr fun _ ha _ hb => hsub b ha hb)
    intro a ha b hb eq
    apply hin ha.1 hb.1
    exact ha.2.trans ((congrArg (v (f x) + ·) eq).trans hb.2.symm)
  have en : n = 1 := le_antisymm le hn
  exact simple_inverse hv hu h0 (by simpa only [Function.comp_apply, en, pow_one] using he)
    hc.continuousAt (e.symm_apply_apply x) (Eventually.of_forall e.apply_symm_apply)

def Dominated (B : CompactComplexCurve.{0}) : Prop :=
  letI := B.topology
  letI := B.charts
  ∃ D : CompactComplexCurve.{0},
    letI := D.topology
    letI := D.charts
    (∃ e, IsSmoothPlaneEmbedding D e) ∧
      ∃ g : D.carrier → B.carrier, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g ∧ ∃ x y, g x ≠ g y

lemma degree_one (B L : CompactComplexCurve.{0}) :
    letI := B.topology
    letI := B.charts
    letI := L.topology
    letI := L.charts
    (∃ e, IsSmoothPlaneEmbedding L e) →
    ∀ f : B.carrier → L.carrier, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f →
    (∃ x y, f x ≠ f y) → (∀ l, (f ⁻¹' {l}).ncard ≤ 1) → Dominated B := by
  let := B.topology
  let := B.charts
  let := B.analytic
  let := L.topology
  let := L.charts
  let := L.analytic
  intro e f hf nc hd
  obtain ⟨ho, hs, hfin⟩ := H1_holds B L f hf nc
  have hi : Function.Injective f := fun x y h =>
    (ncard_le_one (hfin (f y))).mp (hd _) x h y rfl
  obtain ⟨j, hj, sj⟩ := inverse_of_injective hf ho hs hi
  obtain ⟨a, b, ne⟩ := nc
  obtain ⟨c, hc⟩ := sj a
  obtain ⟨d, hd'⟩ := sj b
  exact ⟨L, e, j, hj, c, d, fun h => ne (congrArg f (hc.symm.trans (h.trans hd')))⟩


-- On an open map with at most two points per fiber, each point of a
-- two-point fiber is regular. At a branch point the local involution is
-- negation in a square parameter.
def Regular (f : M → N) (x : M) : Prop := ∃ s ∈ 𝓝 x, InjOn f s

def Single (f : M → N) (x : M) : Prop := ∀ y, f y = f x → y = x

omit [ChartedSpace ℂ M] [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω M] [IsManifold 𝓘(ℂ, ℂ) ω N] in
lemma regular_open (f : M → N) : IsOpen {x | Regular f x} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨s, hs, hi⟩
  filter_upwards [eventually_mem_nhds_iff.mpr hs] with y hy
  exact ⟨s, hy, hi⟩

omit [IsManifold 𝓘(ℂ, ℂ) ω N] in
lemma two_alternatives {f : M → N} {x : M} (hf : Hol f x) (ho : IsOpenMap f)
    (hfin : ∀ y, (f ⁻¹' {y}).Finite) (hd : ∀ y, (f ⁻¹' {y}).ncard ≤ 2)
    {v : N → ℂ} (hv : Parameter v (f x)) :
    (Regular f x ∧ ∃ u : M → ℂ, Parameter u x ∧ u x = 0 ∧
      ∀ᶠ y in 𝓝 x, v (f y) = v (f x) + u y) ∨
    (¬ Regular f x ∧ ∃ u : M → ℂ, Parameter u x ∧ u x = 0 ∧
      ∀ᶠ y in 𝓝 x, v (f y) = v (f x) + u y ^ 2) := by
  obtain ⟨n, u, hn, hu, h0, he⟩ :=
    local_power (hv.hol.comp _ hf) (not_constant ho x hv)
  obtain ⟨s, hs, hin⟩ := hv.inj
  let t := {y | f y ∈ s ∧ v (f y) = v (f x) + u y ^ n}
  have ht : t ∈ 𝓝 x := inter_mem (hf.continuousAt hs) he
  have eq : ∀ y ∈ t, ∀ z ∈ t, u y ^ n = u z ^ n → f y = f z := by
    intro y hy z hz h
    exact hin hy.1 hz.1 (hy.2.trans ((congrArg (v (f x) + ·) h).trans hz.2.symm))
  have le := bound_local hu h0 hn ht hfin hd eq
  rcases (show n = 1 ∨ n = 2 by clear * - hn le; omega) with h | h
  · left
    obtain ⟨a, ha, hi⟩ := hu.inj
    refine ⟨⟨t ∩ a, inter_mem ht ha, ?_⟩, u, hu, h0, ?_⟩
    · intro y hy z hz e
      apply hi hy.2 hz.2
      have k := hy.1.2.symm.trans ((congrArg v e).trans hz.1.2)
      simpa only [h, pow_one, add_right_inj] using k
    · simpa only [Function.comp_apply, h, pow_one] using he
  · right
    refine ⟨?_, u, hu, h0, by simpa only [Function.comp_apply, h] using he⟩
    rintro ⟨a, ha, hi⟩
    obtain ⟨p, hp, hpt, c, hc⟩ := count_near hu h0 hn (inter_mem ht ha)
    subst n
    have e : (0 : Fin 2) = 1 := hp (hi (hpt 0).2 (hpt 1).2
      (eq _ (hpt 0).1 _ (hpt 1).1 ((hc 0).trans (hc 1).symm)))
    exact zero_ne_one e

variable [T2Space M] [T2Space N]

omit [ChartedSpace ℂ M] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω M] [IsManifold 𝓘(ℂ, ℂ) ω N] [T2Space N] in
lemma double_regular {f : M → N} (hf : Continuous f) (ho : IsOpenMap f)
    (hfin : ∀ y, (f ⁻¹' {y}).Finite) (hd : ∀ y, (f ⁻¹' {y}).ncard ≤ 2)
    {x : M} (h : ¬ Single f x) : Regular f x := by
  unfold Single at h
  push Not at h
  obtain ⟨y, he, ne⟩ := h
  obtain ⟨a, b, ha, hb, dis⟩ := t2_separation_nhds ne
  have hn := ho.image_mem_nhds ha
  rw [he] at hn
  refine ⟨b ∩ f ⁻¹' (f '' a), inter_mem hb (hf.continuousAt hn), ?_⟩
  rintro z ⟨hz, w, hw, ew⟩ t ⟨ht, -⟩ e
  have nw : w ≠ z := fun eq => Set.disjoint_left.mp dis hw (eq.symm ▸ hz)
  have sub : {w, z} ⊆ f ⁻¹' {f z} := by
    exact insert_subset ew (singleton_subset_iff.mpr rfl)
  have eq := eq_of_subset_of_ncard_le sub ((hd _).trans (ncard_pair nw).ge) (hfin _)
  have mt : t ∈ ({w, z} : Set M) := by rw [eq]; exact e.symm
  rcases mt with h | h
  · exact False.elim (Set.disjoint_left.mp dis hw ((show t = w from h) ▸ ht))
  · exact (show t = z from h).symm

omit [ChartedSpace ℂ M] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω M] [IsManifold 𝓘(ℂ, ℂ) ω N] [T2Space N] in
lemma double_near {f : M → N} (hf : Continuous f) (ho : IsOpenMap f)
    {x : M} (h : ¬ Single f x) : ∀ᶠ y in 𝓝 x, ¬ Single f y := by
  unfold Single at h
  push Not at h
  obtain ⟨y, he, ne⟩ := h
  obtain ⟨a, b, ha, hb, dis⟩ := t2_separation_nhds ne
  have hn := ho.image_mem_nhds ha
  rw [he] at hn
  filter_upwards [hb, hf.continuousAt hn] with z hz hza
  obtain ⟨w, hw, ew⟩ := hza
  exact fun hs => Set.disjoint_left.mp dis hw ((hs w ew).symm ▸ hz)

omit [T2Space M] [T2Space N] in
lemma branch_near {f : M → N} (hf : ∀ x, Hol f x) (ho : IsOpenMap f)
    (hfin : ∀ y, (f ⁻¹' {y}).Finite) (hd : ∀ y, (f ⁻¹' {y}).ncard ≤ 2)
    {x : M} (hx : ¬ Regular f x) : ∀ᶠ y in 𝓝 x, y ≠ x → ¬ Single f y := by
  obtain ⟨-, u, hu, h0, he⟩ :=
    (two_alternatives (hf x) ho hfin hd (chart_parameter (f x))).resolve_left
      (fun h => hx h.1)
  obtain ⟨v, hv, hl, hr⟩ := hu.inverse
  let r := fun y => v (-u y)
  have nt : Tendsto (fun y => -u y) (𝓝 x) (𝓝 (u x)) := by
    simpa only [h0, neg_zero] using hu.hol.continuousAt.tendsto.neg
  have rt : Tendsto r (𝓝 x) (𝓝 x) := by
    have h := hv.continuousAt.tendsto.comp nt
    rwa [hl.self_of_nhds] at h
  have hs := (hf x).continuousAt (chart_source_mem_nhds ℂ (f x))
  filter_upwards [hl, nt.eventually hr, he, rt.eventually he, hs,
    rt.eventually (eventually_mem_set.mpr hs)] with y hy hr' ey er sy sr
  intro ne single
  have e : f (r y) = f y := by
    apply (chartAt ℂ (f x)).injOn sr sy
    change u (r y) = -u y at hr'
    rw [er, ey, hr', neg_sq]
  change u (r y) = -u y at hr'
  rw [single _ e] at hr'
  have hy0 : u y = 0 := by
    have h : (2 : ℂ) * u y = 0 := by linear_combination hr'
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  exact ne (hy.symm.trans ((congrArg v (hy0.trans h0.symm)).trans hl.self_of_nhds))

variable [CompactSpace M]

omit [T2Space N] in
lemma finite_branch {f : M → N} (hf : ∀ x, Hol f x) (ho : IsOpenMap f)
    (hfin : ∀ y, (f ⁻¹' {y}).Finite) (hd : ∀ y, (f ⁻¹' {y}).ncard ≤ 2) :
    {x | ¬ Regular f x}.Finite := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  refine (regular_open f).isClosed_compl.isCompact.finite ?_
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨s, hs, op, mem⟩ := mem_nhds_iff.mp (branch_near hf ho hfin hd hx)
  refine ⟨s, op, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hn⟩
    exact mem_singleton_iff.mpr (Classical.byContradiction fun ne =>
      hn (double_regular hc ho hfin hd (hs hy ne)))
  · rintro rfl
    exact ⟨mem, hx⟩

lemma single_iff_branch [PreconnectedSpace M] {f : M → N} (hf : ∀ x, Hol f x)
    (ho : IsOpenMap f) (hfin : ∀ y, (f ⁻¹' {y}).Finite)
    (hd : ∀ y, (f ⁻¹' {y}).ncard ≤ 2) (hn : ¬ Function.Injective f) (x : M) :
    Single f x ↔ ¬ Regular f x := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  refine ⟨?_, fun h => Classical.byContradiction fun n => h (double_regular hc ho hfin hd n)⟩
  intro h r
  let s := {y | Single f y ∧ Regular f y}
  have op : IsOpen s := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy, a, ha, ia⟩
    have hne : ∀ᶠ b in 𝓝 (f y), ∀ z ∈ f ⁻¹' {b}, z ∈ a := by
      apply hc.isClosedMap.eventually_nhds_fiber
      intro z hz
      rw [hy z hz]
      exact ha
    filter_upwards [hc.continuousAt.eventually hne, eventually_mem_nhds_iff.mpr ha]
      with z hz hz'
    exact ⟨fun w hw => ia (hz w hw) (hz z rfl) hw, a, hz', ia⟩
  have cl : IsClosed s := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    by_cases e : Single f y
    · have b : ¬ Regular f y := fun t => hy ⟨e, t⟩
      filter_upwards [branch_near hf ho hfin hd b] with z hz
      by_cases eq : z = y
      · rwa [eq]
      · exact fun t => hz eq t.1
    · filter_upwards [double_near hc ho e] with z hz
      exact fun t => hz t.1
  have all : s = univ := IsClopen.eq_univ ⟨cl, op⟩ ⟨x, h, r⟩
  apply hn
  intro y z eq
  have hz : z ∈ s := by rw [all]; trivial
  exact hz.1 y eq


omit [T2Space M] [CompactSpace M] in
lemma parameter_of_inj {f : M → ℂ} {x : M} (hf : Hol f x)
    {s : Set M} (hs : s ∈ 𝓝 x) (hi : InjOn f s) : Parameter f x := by
  have nc : ¬ ∀ᶠ y in 𝓝 x, f y = f x := by
    intro e
    let v := chartAt ℂ x
    have ev : ∀ᶠ z in 𝓝 (v x), z = v x := by
      rw [← (show Parameter v x from chart_parameter x).map_eq, eventually_map]
      filter_upwards [hs, e] with y hy h
      exact congrArg v (hi hy (mem_of_mem_nhds hs) h)
    exact infinite_of_mem_nhds (v x) (show {v x} ∈ 𝓝 (v x) from ev) (finite_singleton _)
  obtain ⟨n, u, hn, hu, h0, he⟩ := local_power hf nc
  obtain ⟨p, hp, ht, c, hc⟩ := count_near hu h0 hn (inter_mem hs he)
  have le : n ≤ 1 := by
    by_contra! h
    let i : Fin n := ⟨0, hn⟩
    let j : Fin n := ⟨1, h⟩
    have eq := (ht i).2.trans ((congrArg (f x + ·)
      ((hc i).trans (hc j).symm)).trans (ht j).2.symm)
    exact Nat.zero_ne_one (congrArg Fin.val (hp (hi (ht i).1 (ht j).1 eq)))
  have en : n = 1 := le_antisymm le hn
  have e : ∀ᶠ y in 𝓝 x, f y = f x + u y := by simpa only [en, pow_one] using he
  obtain ⟨v, hv, hl, hr⟩ := hu.inverse
  have sub : Hol (fun z : ℂ => z - f x) (f x) :=
    hol_iff.mpr (analyticAt_id.sub analyticAt_const)
  have hsub : f x - f x = u x := (sub_self _).trans h0.symm
  have t : Tendsto (fun z : ℂ => z - f x) (𝓝 (f x)) (𝓝 (u x)) := by
    rw [← hsub]
    exact sub.continuousAt
  have tv := hv.continuousAt.tendsto.comp t
  rw [hl.self_of_nhds] at tv
  refine ⟨hf, fun z => v (z - f x), ?_, ?_, ?_⟩
  · exact (show Hol v (f x - f x) by rwa [hsub]).comp
      (f := fun z : ℂ => z - f x) (f x) sub
  · filter_upwards [e, hl] with y hy h
    rw [hy, add_sub_cancel_left, h]
  · filter_upwards [tv.eventually e, t.eventually hr] with z hz h
    simp only [Function.comp_apply] at hz h ⊢
    rw [hz, h]
    abel

-- Homogeneous coordinates need no global choice of a continuous lift.
-- Only their ratios, computed using local holomorphic lifts, enter the charts.
structure Line (a b : M → ℂ) : Prop where
  nz : ∀ x, b x = 0 → a x ≠ 0
  sep : ∀ x y, a x * b y = a y * b x → x = y
  lift : ∀ x, ∃ p q : M → ℂ, Hol p x ∧ Hol q x ∧
    ∀ᶠ y in 𝓝 x, ∃ t : ℂ, t ≠ 0 ∧ p y = t * a y ∧ q y = t * b y

lemma line_of_plane (L : CompactComplexCurve.{0}) :
    letI := L.topology
    letI := L.charts
    ∀ e : L.carrier → Projectivization ℂ (Fin 3 → ℂ), IsSmoothPlaneEmbedding L e →
    (∀ z, ∃ (v : Fin 3 → ℂ) (hv : v ≠ 0), e z = Projectivization.mk ℂ v hv ∧ v 2 = 0) →
    ∃ a b : L.carrier → ℂ, Line a b := by
  let := L.topology
  let := L.charts
  intro e he h
  choose v hv eq hz using h
  refine ⟨fun z => v z 0, fun z => v z 1, ?_, ?_, ?_⟩
  · intro x h1 h0
    apply hv x
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact hz x
  · intro x y hxy
    apply he.1
    rw [eq, eq, Projectivization.mk_eq_mk_iff']
    by_cases h : v y 1 = 0
    · have ne : v y 0 ≠ 0 := by
        intro h0
        apply hv y
        funext i
        fin_cases i
        · exact h0
        · exact h
        · exact hz y
      have hx : v x 1 = 0 := (mul_eq_zero.mp
        (hxy.symm.trans (by rw [h, mul_zero]))).resolve_left ne
      refine ⟨v x 0 / v y 0, ?_⟩
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      fin_cases i
      · exact div_mul_cancel₀ _ ne
      · change v x 0 / v y 0 * v y 1 = v x 1
        rw [h, hx, mul_zero]
      · change v x 0 / v y 0 * v y 2 = v x 2
        rw [hz, hz, mul_zero]
    · refine ⟨v x 1 / v y 1, ?_⟩
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      fin_cases i
      · change v x 1 / v y 1 * v y 0 = v x 0
        rw [div_mul_eq_mul_div, div_eq_iff h, hxy, mul_comm]
      · exact div_mul_cancel₀ _ h
      · change v x 1 / v y 1 * v y 2 = v x 2
        rw [hz, hz, mul_zero]
  · intro x
    obtain ⟨i, g, hg, -, rep⟩ := he.2 x
    have hp (j : Fin 3) : Hol (fun z => g z j) x :=
      (ContinuousLinearMap.proj j : (Fin 3 → ℂ) →L[ℂ] ℂ).contDiff.comp_contMDiffAt hg
    refine ⟨_, _, hp 0, hp 1, ?_⟩
    filter_upwards [rep] with y hy
    obtain ⟨-, hgy, ey⟩ := hy
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ hgy (hv y)).mp
      (ey.symm.trans (eq y))
    exact ⟨t, t.ne_zero, (congrFun ht 0).symm, (congrFun ht 1).symm⟩

namespace Line

variable {a b : M → ℂ}

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma swap (h : Line a b) : Line b a where
  nz x e he := h.nz x he e
  sep x y e := h.sep x y (by rw [mul_comm, ← e, mul_comm])
  lift x := by
    obtain ⟨p, q, hp, hq, eq⟩ := h.lift x
    refine ⟨q, p, hq, hp, ?_⟩
    filter_upwards [eq] with y hy
    obtain ⟨t, ht, e, f⟩ := hy
    exact ⟨t, ht, f, e⟩

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma move (h : Line a b) (s : Set M) (hs : s.Finite) :
    ∃ d : M → ℂ, Line a d ∧ ∀ x ∈ s, d x ≠ 0 := by
  obtain ⟨c, hc⟩ := (hs.image (fun y => b y / a y)).exists_notMem
  refine ⟨fun y => b y - c * a y, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x e hx
    exact h.nz x (by simpa [hx] using e) hx
  · intro x y e
    apply h.sep
    linear_combination e
  · intro x
    obtain ⟨p, q, hp, hq, eq⟩ := h.lift x
    have hconst : Hol (fun _ : M => c) x := contMDiffAt_const
    refine ⟨p, fun y => q y - c * p y, hp, hq.sub (hconst.mul hp), ?_⟩
    filter_upwards [eq] with y hy
    obtain ⟨t, ht, ep, eq⟩ := hy
    exact ⟨t, ht, ep, by rw [ep, eq]; ring⟩
  · intro x hx e
    have ne : a x ≠ 0 := fun ha => h.nz x (by simpa [ha] using e) ha
    exact hc ⟨x, hx, (div_eq_iff ne).mpr (sub_eq_zero.mp e)⟩

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma affine_open (h : Line a b) : IsOpen {y | b y ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨p, q, -, hq, eq⟩ := h.lift x
  obtain ⟨t, ht, -, eqx⟩ := eq.self_of_nhds
  have ne : q x ≠ 0 := by rw [eqx]; exact mul_ne_zero ht hx
  filter_upwards [eq, hq.continuousAt.eventually_ne ne] with y hy hn
  obtain ⟨r, -, -, e⟩ := hy
  intro hb
  exact hn (e.trans (by rw [hb, mul_zero]))

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma affine_inj (h : Line a b) : InjOn (a / b) {y | b y ≠ 0} := by
  intro x hx y hy e
  exact h.sep x y ((div_eq_div_iff hx hy).mp e)

omit [T2Space M] [CompactSpace M] in
lemma affine_parameter (h : Line a b) {x : M} (hx : b x ≠ 0) :
    Parameter (a / b) x := by
  obtain ⟨p, q, hp, hq, eq⟩ := h.lift x
  obtain ⟨t, ht, -, eqx⟩ := eq.self_of_nhds
  have ne : q x ≠ 0 := by rw [eqx]; exact mul_ne_zero ht hx
  refine parameter_of_inj ((hp.div₀ hq ne).congr_of_eventuallyEq ?_)
    (h.affine_open.mem_nhds hx) h.affine_inj
  filter_upwards [eq] with y hy
  obtain ⟨r, hr, ep, eq⟩ := hy
  simp only [Pi.div_apply, ep, eq, mul_div_mul_left _ _ hr]

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma closed_graph (h : Line a b) :
    IsClosed {t : M × ℂ | a t.1 = t.2 * b t.1} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, z⟩ hx
  change a x ≠ z * b x at hx
  obtain ⟨p, q, hp, hq, eq⟩ := h.lift x
  obtain ⟨t, ht, ep, eqx⟩ := eq.self_of_nhds
  have ne : p x - z * q x ≠ 0 := by
    rw [ep, eqx, mul_left_comm z, ← mul_sub]
    exact mul_ne_zero ht (sub_ne_zero.mpr hx)
  have hf : ContinuousAt Prod.fst (x, z) := continuousAt_fst
  have c : ContinuousAt (fun y : M × ℂ => p y.1 - y.2 * q y.1) (x, z) :=
    (hp.continuousAt.comp hf).sub (continuousAt_snd.mul (hq.continuousAt.comp hf))
  filter_upwards [c.eventually_ne ne, hf.eventually eq] with y hy hr
  obtain ⟨r, -, e, e'⟩ := hr
  intro k
  change a y.1 = y.2 * b y.1 at k
  exact hy (by rw [e, e', k]; ring)

omit [T2Space M] in
lemma affine_surj [Nontrivial M] (h : Line a b) (z : ℂ) :
    ∃ x, b x ≠ 0 ∧ (a / b) x = z := by
  let s := {x | b x ≠ 0}
  have op : IsOpen ((a / b) '' s) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    rw [← (h.affine_parameter hx).map_eq]
    exact image_mem_map (h.affine_open.mem_nhds hx)
  have cl : IsClosed ((a / b) '' s) := by
    have eq : (a / b) '' s = Prod.snd '' {t : M × ℂ | a t.1 = t.2 * b t.1} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(x, (a / b) x), (div_mul_cancel₀ (a x) hx).symm, rfl⟩
      · rintro ⟨⟨x, z⟩, hx, rfl⟩
        change a x = z * b x at hx
        have hb : b x ≠ 0 := fun e => h.nz x e (hx.trans (by rw [e, mul_zero]))
        exact ⟨x, hb, (div_eq_iff hb).mpr hx⟩
    rw [eq]
    exact isClosedMap_snd_of_compactSpace _ h.closed_graph
  obtain ⟨x, y, ne⟩ := exists_pair_ne M
  have sn : s.Nonempty := by
    by_contra e
    have hb (w : M) : b w = 0 := Classical.byContradiction fun t => e ⟨w, t⟩
    exact ne (h.sep x y (by rw [hb, hb, mul_zero, mul_zero]))
  have all := IsClopen.eq_univ ⟨cl, op⟩ (sn.image (a / b))
  exact show z ∈ (a / b) '' s by rw [all]; trivial

end Line


def poly (s : Finset ℂ) (z : ℂ) := ∏ c ∈ s, (z - c)

lemma poly_analytic (s : Finset ℂ) (z : ℂ) : AnalyticAt ℂ (poly s) z :=
  Finset.analyticAt_fun_prod (f := fun c w => w - c) s fun _ _ =>
    analyticAt_id.sub analyticAt_const

lemma poly_ne {s : Finset ℂ} {z : ℂ} (hz : z ∉ s) : poly s z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hc => sub_ne_zero.mpr (fun e => hz (e.symm ▸ hc))

-- A square root on the covering curve records a choice of labels on the
-- sheets. At a ramification value both labels specialize to zero.
def Separates (f : M → N) (v : N → ℂ) (s : Finset ℂ) (w : M → ℂ) (l : N) : Prop :=
  (∀ x, f x = l → Hol w x ∧ w x ^ 2 = poly s (v l)) ∧ InjOn w (f ⁻¹' {l})

structure Double (f : M → N) : Prop where
  hol : ∀ x, Hol f x
  op : IsOpenMap f
  onto : Function.Surjective f
  fin : ∀ l, (f ⁻¹' {l}).Finite
  deg : ∀ l, (f ⁻¹' {l}).ncard ≤ 2
  noninj : ¬ Function.Injective f

namespace Double

variable {f : M → N} {v : N → ℂ} {s : Finset ℂ}

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [IsManifold 𝓘(ℂ, ℂ) ω N] [T2Space M] [T2Space N] [CompactSpace M] in
lemma cont (h : Double f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.hol x).continuousAt

lemma simple_root [PreconnectedSpace M] (h : Double f) {x : M} (hx : ¬ Regular f x)
    (hv : Parameter v (f x)) (hs : v (f x) ∈ s) :
    ∃ w : M → ℂ, ∀ᶠ l in 𝓝 (f x), Separates f v s w l := by
  obtain ⟨-, u, hu, h0, he⟩ :=
    (two_alternatives (h.hol x) h.op h.fin h.deg hv).resolve_left (fun t => hx t.1)
  have single := (single_iff_branch h.hol h.op h.fin h.deg h.noninj x).mpr hx
  let t := s.erase (v (f x))
  obtain ⟨r, hr, ne, er⟩ := root_unit zero_lt_two (poly_analytic t (v (f x)))
    (poly_ne (by simp [t]))
  let w := fun y => u y * r (v (f y))
  have hvf : Hol (fun y => v (f y)) x := hv.hol.comp x (h.hol x)
  have hw : Hol w x := hu.hol.mul ((hol_iff.mpr hr).comp x hvf)
  obtain ⟨a, ha, hi⟩ := hu.inj
  have ct := (hv.hol.comp _ (h.hol x)).continuousAt
  have ht : ∀ᶠ y in 𝓝 x, Hol w y ∧ w y ^ 2 = poly s (v (f y)) ∧
      y ∈ a ∧ r (v (f y)) ≠ 0 := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hw, he, ha,
      ct.eventually er, ct.eventually (hr.continuousAt.eventually_ne ne)] with y hy ey ay ry ny
    simp only [Function.comp_apply] at ey ry ny
    refine ⟨hy, ?_, ay, ny⟩
    change (u y * r (v (f y))) ^ 2 = ∏ c ∈ s, (v (f y) - c)
    rw [mul_pow, ry, ← s.mul_prod_erase (fun c => v (f y) - c) hs]
    have e : v (f y) - v (f x) = u y ^ 2 := by rw [ey, add_sub_cancel_left]
    rw [e]; rfl
  have all := h.cont.isClosedMap.eventually_nhds_fiber (p := fun y =>
    Hol w y ∧ w y ^ 2 = poly s (v (f y)) ∧ y ∈ a ∧ r (v (f y)) ≠ 0) (f x)
    (fun y hy => by rw [single y hy]; exact ht)
  refine ⟨w, ?_⟩
  filter_upwards [all] with l hl
  constructor
  · intro y hy
    exact ⟨(hl y hy).1, (hl y hy).2.1.trans (congrArg (poly s ∘ v) hy)⟩
  · intro y hy z hz e
    change f y = l at hy
    change f z = l at hz
    change u y * r (v (f y)) = u z * r (v (f z)) at e
    rw [hz, ← hy] at e
    exact hi (hl y hy).2.2.1 (hl z hz).2.2.1 (mul_right_cancel₀ (hl y hy).2.2.2 e)

lemma split_root [PreconnectedSpace M] (h : Double f) {x : M} (hx : Regular f x)
    (hv : Parameter v (f x)) (hs : v (f x) ∉ s) :
    ∃ w : M → ℂ, ∀ᶠ l in 𝓝 (f x), Separates f v s w l := by
  have ns : ¬ Single f x :=
    fun h' => (single_iff_branch h.hol h.op h.fin h.deg h.noninj x).mp h' hx
  unfold Single at ns
  push Not at ns
  obtain ⟨y, ey, ne⟩ := ns
  obtain ⟨a, b, oa, ob, ay, bx, dis⟩ := t2_separation ne
  obtain ⟨r, hr, nr, er⟩ := root_unit zero_lt_two (poly_analytic s (v (f x))) (poly_ne hs)
  let w := fun z => if z ∈ a then r (v (f z)) else -r (v (f z))
  have nt : ∀ᶠ l in 𝓝 (f x), ∃ p ∈ a, ∃ q ∈ b, f p = l ∧ f q = l := by
    have ha := h.op.image_mem_nhds (oa.mem_nhds ay)
    rw [ey] at ha
    filter_upwards [ha, h.op.image_mem_nhds (ob.mem_nhds bx)] with l hl hk
    obtain ⟨p, hp, ep⟩ := hl
    obtain ⟨q, hq, eq⟩ := hk
    exact ⟨p, hp, q, hq, ep, eq⟩
  have rh : Hol (r ∘ v) (f x) := (hol_iff.mpr hr).comp _ hv.hol
  refine ⟨w, ?_⟩
  filter_upwards [nt, (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp rh,
    rh.continuousAt.eventually_ne nr, hv.hol.continuousAt.eventually er] with l hl ha hn he
  obtain ⟨p, hp, q, hq, ep, eq⟩ := hl
  have np : p ≠ q := fun e => Set.disjoint_left.mp dis hp (e.symm ▸ hq)
  have sub : {p, q} ⊆ f ⁻¹' {l} := insert_subset ep (singleton_subset_iff.mpr eq)
  have pair := eq_of_subset_of_ncard_le sub ((h.deg _).trans (ncard_pair np).ge) (h.fin _)
  have wp : w =ᶠ[𝓝 p] (r ∘ v) ∘ f :=
    (oa.eventually_mem hp).mono fun _ hz => if_pos hz
  have wq : w =ᶠ[𝓝 q] -((r ∘ v) ∘ f) :=
    (ob.eventually_mem hq).mono fun _ hz => if_neg (Set.disjoint_right.mp dis hz)
  have ewp : w p = r (v l) := by rw [wp.eq_of_nhds]; simp only [Function.comp_apply, ep]
  have ewq : w q = -r (v l) := by rw [wq.eq_of_nhds]; simp only [Pi.neg_apply,
    Function.comp_apply, eq]
  have d : w p ≠ w q := by
    rw [ewp, ewq]
    intro e
    have hzero : (2 : ℂ) * r (v l) = 0 := by linear_combination e
    exact hn ((mul_eq_zero.mp hzero).resolve_left two_ne_zero)
  constructor
  · intro z hz
    have hz' : z ∈ ({p, q} : Set M) := by rw [pair]; exact hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz'
    rcases hz' with hzp | hzq
    · subst z
      have hh : Hol (r ∘ v) (f p) := by rwa [ep]
      exact ⟨(hh.comp _ (h.hol p)).congr_of_eventuallyEq wp, by rw [ewp, he]⟩
    · subst z
      have hh : Hol (r ∘ v) (f q) := by rwa [eq]
      exact ⟨(hh.comp _ (h.hol q)).neg.congr_of_eventuallyEq wq, by rw [ewq, neg_sq, he]⟩
  · rw [← pair]
    exact injOn_pair.mpr fun e => (d e).elim

end Double


structure LocalModel (f : M → N) (a b : N → ℂ) (s : Finset ℂ) : Prop where
  cover : Double f
  line : Line a b
  affine : ∀ z : ℂ, ∃ l, b l ≠ 0 ∧ (a / b) l = z
  infinity : ∃ l, b l = 0
  finite_chart : ∀ x, ¬ Regular f x → b (f x) ≠ 0
  branch : ∀ x, b (f x) ≠ 0 → ((a / b) (f x) ∈ s ↔ ¬ Regular f x)
  roots : ∀ l, b l ≠ 0 → ∃ w : M → ℂ, ∀ᶠ y in 𝓝 l, Separates f (a / b) s w y

lemma local_model [PreconnectedSpace M] [CompactSpace N] [Nontrivial N]
    {f : M → N} (h : Double f) {a b : N → ℂ} (line : Line a b) :
    ∃ d : N → ℂ, ∃ s : Finset ℂ, LocalModel f a d s := by
  let c := {x | ¬ Regular f x}
  have hc : c.Finite := finite_branch h.hol h.op h.fin h.deg
  obtain ⟨d, hd, hm⟩ := line.move _ (hc.image f)
  let v := a / d
  let s := (hc.image (v ∘ f)).toFinset
  have fin (x : M) (hx : ¬ Regular f x) : d (f x) ≠ 0 := hm _ ⟨x, hx, rfl⟩
  have br (x : M) (hx : d (f x) ≠ 0) : v (f x) ∈ s ↔ ¬ Regular f x := by
    rw [show s = (hc.image (v ∘ f)).toFinset from rfl, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨y, hy, e⟩
      have eq : f y = f x := hd.affine_inj (fin y hy) hx e
      have yx := (single_iff_branch h.hol h.op h.fin h.deg h.noninj y).mpr hy x eq.symm
      rwa [yx]
    · exact fun hn => ⟨x, hn, rfl⟩
  refine ⟨d, s, h, hd, hd.affine_surj, ?_, fin, br, ?_⟩
  · obtain ⟨l, hl, el⟩ := hd.swap.affine_surj 0
    exact ⟨l, (div_eq_zero_iff.mp el).resolve_right hl⟩
  · intro l hl
    obtain ⟨x, rfl⟩ := h.onto l
    have hv := hd.affine_parameter hl
    by_cases r : Regular f x
    · exact h.split_root r hv (fun hs => (br x hl).mp hs r)
    · exact h.simple_root r hv ((br x hl).mpr r)

open Metric

section Continuation

-- Continue a choice of sign through the branch values as well. Two local
-- choices agree up to sign as germs. Once normalized at zero they agree
-- throughout every convex overlap. A nearest omitted point would allow
-- extension to an open thickening of the segment from zero to that point.

variable {X : Type} {i : X → ℂ} {R : X → Prop} {P : (X → ℂ) → ℂ → Prop}

def Match (i : X → ℂ) (R : X → Prop) (w u : X → ℂ) (z : ℂ) : Prop :=
  ∀ x, R x → i x = z → w x = u x

structure BranchData (i : X → ℂ) (R : X → Prop) (P : (X → ℂ) → ℂ → Prop) : Prop where
  loc : ∀ z, ∃ w, ∀ᶠ y in 𝓝 z, P w y
  neg : ∀ w z, P w z → P (-w) z
  locality : ∀ w u z, P w z → (∀ᶠ y in 𝓝 z, Match i R w u y) → P u z
  signs : ∀ w u z, P w z → P u z →
    (∀ᶠ y in 𝓝 z, Match i R w u y) ∨ (∀ᶠ y in 𝓝 z, Match i R w (-u) y)
  distinct : ∀ w z, P w z → ¬ ∀ᶠ y in 𝓝 z, Match i R w (-w) y

namespace BranchData

lemma agree (h : BranchData i R P) {s : Set ℂ} (hc : Convex ℝ s)
    {w u : X → ℂ} (hw : ∀ z ∈ s, P w z) (hu : ∀ z ∈ s, P u z)
    {a : ℂ} (ha : a ∈ s) (he : ∀ᶠ y in 𝓝 a, Match i R w u y) :
    ∀ z ∈ s, Match i R w u z := by
  let A := interior {z | Match i R w u z}
  let B := interior {z | Match i R w (-u) z}
  have dis : Disjoint (s ∩ A) (s ∩ B) := by
    rw [Set.disjoint_left]
    rintro z ⟨hz, ha'⟩ ⟨-, hb'⟩
    apply h.distinct u z (hu z hz)
    have ta : ∀ᶠ y in 𝓝 z, Match i R w u y := mem_interior_iff_mem_nhds.mp ha'
    have tb : ∀ᶠ y in 𝓝 z, Match i R w (-u) y := mem_interior_iff_mem_nhds.mp hb'
    filter_upwards [ta, tb] with y ey fy
    exact fun x hx ex => (ey x hx ex).symm.trans (fy x hx ex)
  have sub : s ⊆ A ∪ B := by
    intro z hz
    exact (h.signs w u z (hw z hz) (hu z hz)).imp
      mem_interior_iff_mem_nhds.mpr mem_interior_iff_mem_nhds.mpr
  intro z hz
  suffices z ∈ A from interior_subset this
  by_contra hn
  obtain ⟨y, hy, ya, yb⟩ := hc.isPreconnected A B isOpen_interior isOpen_interior sub
    ⟨a, ha, mem_interior_iff_mem_nhds.mpr he⟩ ⟨z, hz, (sub hz).resolve_left hn⟩
  exact Set.disjoint_left.mp dis ⟨hy, ya⟩ ⟨hy, yb⟩

lemma continue_branches (h : BranchData i R P) : ∃ w, ∀ z, P w z := by
  obtain ⟨w₀, hw₀⟩ := h.loc 0
  let patch := fun (s : Set ℂ) (w : X → ℂ) =>
    IsOpen s ∧ Convex ℝ s ∧ (0 : ℂ) ∈ s ∧ (∀ z ∈ s, P w z) ∧
      ∀ᶠ y in 𝓝 0, Match i R w w₀ y
  let U := {z : ℂ | ∃ s w, patch s w ∧ z ∈ s}
  have op : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨s, w, hp, hz⟩
    exact mem_of_superset (hp.1.mem_nhds hz) fun y hy => ⟨s, w, hp, hy⟩
  have init : (0 : ℂ) ∈ U := by
    obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hw₀
    exact ⟨ball 0 r, w₀, ⟨isOpen_ball, convex_ball _ _, mem_ball_self hr,
      fun _ hz => sub hz, Eventually.of_forall fun _ _ _ _ => rfl⟩, mem_ball_self hr⟩
  have choices (z : ℂ) : ∃ u : X → ℂ, z ∈ U → ∃ s, patch s u ∧ z ∈ s := by
    by_cases hz : z ∈ U
    · obtain ⟨s, w, hp, hs⟩ := hz
      exact ⟨w, fun _ => ⟨s, hp, hs⟩⟩
    · exact ⟨w₀, fun e => (hz e).elim⟩
  choose u hu using choices
  let W := fun x => u (i x) x
  have comp {s w} (hp : patch s w) (z) (hz : z ∈ s) : Match i R w W z := by
    obtain ⟨t, ht, hzt⟩ := hu z ⟨s, w, hp, hz⟩
    have eq : ∀ᶠ y in 𝓝 0, Match i R w (u z) y := by
      filter_upwards [hp.2.2.2.2, ht.2.2.2.2] with y hy ey
      exact fun x hx e => (hy x hx e).trans (ey x hx e).symm
    have k := h.agree (hp.2.1.inter ht.2.1) (fun y hy => hp.2.2.2.1 y hy.1)
      (fun y hy => ht.2.2.2.1 y hy.2) ⟨hp.2.2.1, ht.2.2.1⟩ eq z ⟨hz, hzt⟩
    intro x hx e
    exact (k x hx e).trans (by unfold W; rw [e])
  have good : ∀ z ∈ U, P W z := by
    rintro z ⟨s, w, hp, hz⟩
    exact h.locality w W z (hp.2.2.2.1 _ hz) ((hp.1.eventually_mem hz).mono (comp hp))
  refine ⟨W, fun z => good z ?_⟩
  by_contra nz
  obtain ⟨a, ha, da⟩ := op.isClosed_compl.exists_infDist_eq_dist ⟨z, nz⟩ 0
  have na : a ≠ 0 := fun e => ha (e.symm ▸ init)
  let D := ball (0 : ℂ) ‖a‖
  have d0 : (0 : ℂ) ∈ D := mem_ball_self (norm_pos_iff.mpr na)
  have sub : D ⊆ U := by
    intro y hy
    by_contra hn
    have t := infDist_le_dist_of_mem (x := (0 : ℂ)) (show y ∈ Uᶜ from hn)
    rw [da, dist_zero_left, dist_comm] at t
    exact (not_lt.mpr t) (mem_ball.mp hy)
  obtain ⟨v, hv⟩ := h.loc a
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hv
  let V := ball a r
  have ca : a ∈ closure D := by
    unfold D
    rw [closure_ball _ (norm_ne_zero_iff.mpr na)]
    simp
  obtain ⟨p, pv, pd⟩ := mem_closure_iff_nhds.mp ca V (ball_mem_nhds _ hr)
  have alt : ∃ q, (∀ y ∈ V, P q y) ∧ ∀ᶠ y in 𝓝 p, Match i R W q y := by
    rcases h.signs W v p (good p (sub pd)) (hr' pv) with e | e
    · exact ⟨v, fun _ hy => hr' hy, e⟩
    · exact ⟨-v, fun y hy => h.neg v y (hr' hy), e⟩
  obtain ⟨q, hq, eq⟩ := alt
  have ov : IsOpen V := isOpen_ball
  have od : IsOpen D := isOpen_ball
  have cd : Convex ℝ D := convex_ball _ _
  have cv : Convex ℝ V := convex_ball _ _
  have same := h.agree (cd.inter cv) (fun y hy => good y (sub hy.1))
    (fun y hy => hq y hy.2) ⟨pd, pv⟩ eq
  let F := fun x => if i x ∈ D then W x else q x
  have left (y) (hy : y ∈ D) : Match i R W F y := by
    intro x _ e
    simp [F, e, hy]
  have right (y) (hy : y ∈ V) : Match i R q F y := by
    intro x hx e
    by_cases ey : y ∈ D
    · exact (same y ⟨ey, hy⟩ x hx e).symm.trans (left y ey x hx e)
    · simp [F, e, ey]
  have works (y) (hy : y ∈ D ∪ V) : P F y := by
    rcases hy with hd | hv'
    · exact h.locality W F y (good y (sub hd)) ((od.eventually_mem hd).mono left)
    · exact h.locality q F y (hq y hv') ((ov.eventually_mem hv').mono right)
  have sc : IsCompact (segment ℝ (0 : ℂ) a) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have incl : segment ℝ (0 : ℂ) a ⊆ D ∪ V := by
    rw [segment_eq_image]
    rintro _ ⟨t, ht, rfl⟩
    simp only [smul_zero, zero_add]
    rcases ht.2.eq_or_lt with e | lt
    · right
      rw [e, one_smul]
      exact mem_ball_self hr
    · left
      rw [show D = ball 0 ‖a‖ from rfl, mem_ball, dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_lt_of_lt_one_left (norm_pos_iff.mpr na) lt
  obtain ⟨δ, pos, incl'⟩ := sc.exists_thickening_subset_open (od.union ov) incl
  have thick := self_subset_thickening pos (segment ℝ (0 : ℂ) a)
  apply ha
  refine ⟨_, F, ⟨isOpen_thickening, (convex_segment _ _).thickening _,
    thick (left_mem_segment _ _ _), fun _ hy => works _ (incl' hy), ?_⟩,
    thick (right_mem_segment _ _ _)⟩
  obtain ⟨s, w, hp, hzero⟩ := init
  filter_upwards [od.eventually_mem d0, hp.1.eventually_mem hzero, hp.2.2.2.2] with y dy sy ey
  intro x hx ex
  exact (left y dy x hx ex).symm.trans ((comp hp y sy x hx ex).symm.trans (ey x hx ex))

end BranchData
end Continuation

omit [T2Space M] [CompactSpace M] in
lemma square_germ {w u : M → ℂ} {x : M} (hw : Hol w x) (hu : Hol u x)
    (he : ∀ᶠ y in 𝓝 x, w y ^ 2 = u y ^ 2) :
    (∀ᶠ y in 𝓝 x, w y = u y) ∨ (∀ᶠ y in 𝓝 x, w y = -u y) := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have inv : Hol e.symm (e x) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := x)).contMDiffAt
      (chart_target_mem_nhds ℂ x)
  have back := e.symm_map_nhds_eq hx
  rw [← back, eventually_map] at he
  simp only [← back, eventually_map]
  have wa := hol_iff.mp ((show Hol w (e.symm (e x)) by rwa [e.left_inv hx]).comp _ inv)
  have ua := hol_iff.mp ((show Hol u (e.symm (e x)) by rwa [e.left_inv hx]).comp _ inv)
  rcases wa.eventually_eq_or_eventually_ne ua with a | a
  · exact Or.inl a
  rcases wa.eventually_eq_or_eventually_ne ua.neg with b | b
  · exact Or.inr b
  obtain ⟨z, hz, ne, ne'⟩ := ((he.filter_mono
    (nhdsWithin_le_nhds (s := {e x}ᶜ))).and (a.and b)).exists
  exact False.elim ((sq_eq_sq_iff_eq_or_eq_neg.mp hz).elim ne ne')

omit [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω M] [IsManifold 𝓘(ℂ, ℂ) ω N] [T2Space M] [T2Space N] [CompactSpace M] in
lemma Separates.neg {f : M → N} {v : N → ℂ} {s : Finset ℂ} {w : M → ℂ} {l : N}
    (h : Separates f v s w l) : Separates f v s (-w) l := by
  refine ⟨fun x hx => ⟨(h.1 x hx).1.neg, ?_⟩, ?_⟩
  · rw [Pi.neg_apply, neg_sq, (h.1 x hx).2]
  · exact fun _ hx _ hy e => h.2 hx hy (neg_injective e)

omit [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω M] [IsManifold 𝓘(ℂ, ℂ) ω N] [T2Space M] [T2Space N] [CompactSpace M] in
lemma Separates.agree {f : M → N} {v : N → ℂ} {s : Finset ℂ} {w u : M → ℂ}
    {x : M} (h : Separates f v s w (f x)) (k : Separates f v s u (f x))
    (e : w x = u x) {y : M} (hy : f y = f x) : w y = u y := by
  by_cases a : y = x
  · rwa [a]
  have hw : w y = -w x := (sq_eq_sq_iff_eq_or_eq_neg.mp
    ((h.1 y hy).2.trans (h.1 x rfl).2.symm)).resolve_left (fun t => a (h.2 hy rfl t))
  have hu : u y = -u x := (sq_eq_sq_iff_eq_or_eq_neg.mp
    ((k.1 y hy).2.trans (k.1 x rfl).2.symm)).resolve_left (fun t => a (k.2 hy rfl t))
  rw [hw, hu, e]

namespace LocalModel

variable [CompactSpace N]
variable {f : M → N} {a b : N → ℂ} {s : Finset ℂ}

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
omit [T2Space N] [CompactSpace N] in
lemma around (h : LocalModel f a b s) {x : M} (hx : b (f x) ≠ 0) {p : M → Prop}
    (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∀ᶠ z in 𝓝 ((a / b) (f x)), ∃ y, b (f y) ≠ 0 ∧ (a / b) (f y) = z ∧ p y := by
  rw [← (h.line.affine_parameter hx).map_eq, eventually_map,
    ← h.cover.op.map_nhds_eq h.cover.cont.continuousAt, eventually_map]
  filter_upwards [hp, h.cover.cont.continuousAt (h.line.affine_open.mem_nhds hx)] with y hy hb
  exact ⟨y, hb, rfl, hy⟩

omit [T2Space M] [CompactSpace M] in
omit [T2Space N] [CompactSpace N] in
lemma global_root (h : LocalModel f a b s) :
    ∃ w : M → ℂ, ∀ l, b l ≠ 0 → Separates f (a / b) s w l := by
  let v := a / b
  let i := v ∘ f
  let R := fun x => b (f x) ≠ 0
  let Q := fun (w : M → ℂ) (z : ℂ) =>
    ∀ l, b l ≠ 0 → v l = z → Separates f v s w l
  let P := fun w z => ∀ᶠ t in 𝓝 z, Q w t
  have sur (z : ℂ) : ∃ x, R x ∧ i x = z := by
    obtain ⟨l, hl, el⟩ := h.affine z
    obtain ⟨x, rfl⟩ := h.cover.onto l
    exact ⟨x, hl, el⟩
  have neg (w z) (hw : P w z) : P (-w) z :=
    hw.mono fun _ hy l hl el => (hy l hl el).neg
  have common (w u z) (hw : P w z) (hu : P u z) (x : M) (hx : R x) (ex : i x = z)
      (e : ∀ᶠ y in 𝓝 x, w y = u y) : ∀ᶠ t in 𝓝 z, Match i R w u t := by
    have t := h.around hx e
    change ∀ᶠ t in 𝓝 (i x), _ at t
    rw [ex] at t
    filter_upwards [t, hw, hu] with y hy hwy huy
    obtain ⟨p, hp, ep, eq⟩ := hy
    intro q hq eq'
    have ef : f q = f p := h.line.affine_inj hq hp (eq'.trans ep.symm)
    exact (hwy _ hp ep).agree (huy _ hp ep) eq ef
  have data : BranchData i R P := by
    refine ⟨?_, neg, ?_, ?_, ?_⟩
    · intro z
      obtain ⟨l, hl, rfl⟩ := h.affine z
      obtain ⟨w, hw⟩ := h.roots l hl
      refine ⟨w, eventually_eventually_nhds.mpr ?_⟩
      rw [← (h.line.affine_parameter hl).map_eq, eventually_map]
      filter_upwards [hw, h.line.affine_open.eventually_mem hl] with y hy by'
      intro m hm em
      rwa [h.line.affine_inj hm by' em]
    · intro w u z hw eq
      filter_upwards [hw, eventually_eventually_nhds.mpr eq] with t ht et
      intro l hl el
      have a' := ht l hl el
      have same (x) (hx : f x = l) : u x = w x := by
        apply Eq.symm
        exact et.self_of_nhds x (by unfold R; rwa [hx]) (by unfold i; rwa [Function.comp_apply, hx])
      constructor
      · intro x hx
        refine ⟨(a'.1 x hx).1.congr_of_eventuallyEq ?_, by rw [same x hx, (a'.1 x hx).2]⟩
        have ht' : Tendsto i (𝓝 x) (𝓝 t) := by
          rw [← el, ← hx]
          have hb : b (f x) ≠ 0 := by rwa [hx]
          exact (h.line.affine_parameter hb).hol.continuousAt.comp h.cover.cont.continuousAt
        have hb : b (f x) ≠ 0 := by rwa [hx]
        filter_upwards [ht'.eventually et, h.cover.cont.continuousAt
          (h.line.affine_open.mem_nhds hb)] with y ey by'
        exact (ey y by' rfl).symm
      · intro x hx y hy e
        exact a'.2 hx hy ((same x hx).symm.trans (e.trans (same y hy)))
    · intro w u z hw hu
      obtain ⟨x, hx, ex⟩ := sur z
      have wa := hw.self_of_nhds _ hx ex
      have ua := hu.self_of_nhds _ hx ex
      have ti : Tendsto i (𝓝 x) (𝓝 z) := by
        rw [← ex]
        exact (h.line.affine_parameter hx).hol.continuousAt.comp h.cover.cont.continuousAt
      have eq : ∀ᶠ y in 𝓝 x, w y ^ 2 = u y ^ 2 := by
        filter_upwards [ti.eventually hw, ti.eventually hu,
          h.cover.cont.continuousAt (h.line.affine_open.mem_nhds hx)] with y wy uy hy
        exact ((wy _ hy rfl).1 y rfl).2.trans ((uy _ hy rfl).1 y rfl).2.symm
      exact (square_germ (wa.1 x rfl).1 (ua.1 x rfl).1 eq).imp
        (common w u z hw hu x hx ex) (common w (-u) z hw (neg u z hu) x hx ex)
    · intro w z hw e
      obtain ⟨y, ⟨hy, ey⟩, ny⟩ := (infinite_of_mem_nhds z (hw.and e)).exists_notMem_finite
        s.finite_toSet
      obtain ⟨x, hx, ex⟩ := sur y
      have eq : w x = -w x := ey x hx ex
      have zero : (2 : ℂ) * w x = 0 := by linear_combination eq
      have p := ((hy _ hx ex).1 x rfl).2
      have vy : v (f x) = y := ex
      rw [vy, (mul_eq_zero.mp zero).resolve_left two_ne_zero, zero_pow two_ne_zero] at p
      exact poly_ne ny p.symm
  obtain ⟨w, hw⟩ := data.continue_branches
  exact ⟨w, fun l hl => (hw (v l)).self_of_nhds l hl rfl⟩

end LocalModel

def reversePoly (s : Finset ℂ) (z : ℂ) := ∏ c ∈ s, (1 - c * z)

lemma reverse_identity (s : Finset ℂ) {z : ℂ} (ne : z ≠ 0) :
    z ^ s.card * poly s z⁻¹ = reversePoly s z := by
  unfold poly reversePoly
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro c _
  rw [mul_sub, mul_inv_cancel₀ ne, mul_comm]

-- If the finite branch divisor has degree m, the square of z^(m+1) w
-- has order m+2 at infinity. Its root extends across zero, so m is even.
lemma pole_order {s : Finset ℂ} {w : ℂ → ℂ}
    (hw : ∀ᶠ z in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ w z ∧ w z ^ 2 = poly s z⁻¹) :
    ∃ k : ℕ, s.card = 2 * k ∧ ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧ r 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ^ k * w z = r z := by
  let m := s.card
  let F := fun z : ℂ => z ^ (m + 1) * w z
  have f0 : F 0 = 0 := by simp [F]
  have g0 : reversePoly s 0 = 1 := by simp [reversePoly]
  have ga : AnalyticAt ℂ (reversePoly s) 0 :=
    Finset.analyticAt_fun_prod (f := fun c z => 1 - c * z) s fun _ _ =>
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have eq : ∀ᶠ z in 𝓝 (0 : ℂ), F z ^ 2 = z ^ (m + 2) * reversePoly s z := by
    filter_upwards [eventually_nhdsWithin_iff.mp hw] with z hz
    by_cases e : z = 0
    · simp [e, f0]
    · change (z ^ (m + 1) * w z) ^ 2 = _
      have en : (m + 1) * 2 = m + 2 + s.card := by unfold m; ring
      rw [mul_pow, (hz e).2, ← reverse_identity s e, ← pow_mul, ← mul_assoc, ← pow_add, en]
  have ac : AnalyticAt ℂ F 0 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [hw] with z hz
      exact ((analyticAt_id.pow (m + 1)).mul hz.1).differentiableAt
    · have cont : ContinuousAt (fun z : ℂ => F z ^ 2) 0 :=
        (((analyticAt_id.pow (m + 2)).mul ga).continuousAt).congr_of_eventuallyEq eq
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp cont.tendsto (ε ^ 2) (sq_pos_of_pos hε)] with z hz
      simp only [f0, zero_pow two_ne_zero, dist_zero_right, norm_pow] at hz ⊢
      nlinarith
  have nc : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), F z = 0 := by
    intro e
    have gn : reversePoly s 0 ≠ 0 := by rw [g0]; exact one_ne_zero
    have t := e.and (eq.and (ga.continuousAt.eventually_ne gn))
    obtain ⟨z, ⟨fz, ez, gz⟩, ne⟩ := ((t.filter_mono
      (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))).and self_mem_nhdsWithin).exists
    exact mul_ne_zero (pow_ne_zero (m + 2) (show z ≠ 0 from ne)) gz
      (ez.symm.trans (by rw [fz, zero_pow two_ne_zero]))
  obtain ⟨n, r, ar, nr, er⟩ := ac.exists_eventuallyEq_pow_smul_nonzero_iff.mpr nc
  simp only [sub_zero, smul_eq_mul] at er
  have ord : n * 2 = m + 2 := by
    apply AnalyticAt.unique_eventuallyEq_pow_smul_nonzero (𝕜 := ℂ) (z₀ := 0)
      (f := fun z => F z ^ 2)
    · refine ⟨fun z => r z ^ 2, ar.pow 2, pow_ne_zero _ nr, ?_⟩
      filter_upwards [er] with z ez
      simp only [sub_zero, smul_eq_mul, ez, mul_pow, pow_mul]
    · exact ⟨_, ga, by rw [g0]; exact one_ne_zero, by simpa only [sub_zero, smul_eq_mul] using eq⟩
  let k := n - 1
  have em : m = 2 * k := by unfold k; clear * - ord; omega
  refine ⟨k, em, r, ar, nr, ?_⟩
  filter_upwards [er.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz ne
  apply mul_left_cancel₀ (pow_ne_zero n (show z ≠ 0 from ne))
  rw [← mul_assoc, ← pow_add, show n + k = m + 1 by clear * - em ord; omega]
  exact hz

namespace LocalModel

variable [CompactSpace N]
variable {f : M → N} {a b : N → ℂ} {s : Finset ℂ} {w : M → ℂ}

omit [T2Space M] [CompactSpace M] in
omit [T2Space N] [CompactSpace N] in
lemma infinity_parameter (h : LocalModel f a b s) {x : M} (hx : b (f x) = 0) :
    Parameter ((b / a) ∘ f) x := by
  have reg : Regular f x := Classical.byContradiction fun n => h.finite_chart x n hx
  obtain ⟨t, ht, hi⟩ := reg
  have ha := h.line.nz (f x) hx
  have open' := h.line.swap.affine_open
  apply parameter_of_inj ((h.line.swap.affine_parameter ha).hol.comp _ (h.cover.hol x))
    (inter_mem ht (h.cover.cont.continuousAt (open'.mem_nhds ha)))
  exact fun _ hy _ hz e => hi hy.1 hz.1 (h.line.swap.affine_inj hy.2 hz.2 e)

omit [T2Space M] [CompactSpace M] in
omit [T2Space N] [CompactSpace N] in
lemma pole (h : LocalModel f a b s)
    (hw : ∀ l, b l ≠ 0 → Separates f (a / b) s w l)
    {x : M} (hx : b (f x) = 0) :
    ∃ k : ℕ, s.card = 2 * k ∧ ∃ r : M → ℂ, Hol r x ∧ r x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, b (f y) ≠ 0 → ((b / a) (f y)) ^ k * w y = r y := by
  let t := (b / a) ∘ f
  have ht : Parameter t x := h.infinity_parameter hx
  have tz : t x = 0 := by simp [t, hx]
  obtain ⟨j, hj, jl, jr⟩ := ht.inverse
  have jx := jl.self_of_nhds
  rw [tz] at hj jr jx
  have patch : ∀ᶠ z in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ (w ∘ j) z ∧
      (w ∘ j) z ^ 2 = poly s z⁻¹ := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hj, jr] with z hz ez
    intro ne
    have hb : b (f (j z)) ≠ 0 := by
      intro e
      exact ne (ez.symm.trans (by simp [t, e]))
    obtain ⟨ha, he⟩ := (hw _ hb).1 _ rfl
    refine ⟨hol_iff.mp (ha.comp _ hz), he.trans ?_⟩
    apply congrArg (poly s)
    exact (show (a / b) (f (j z)) = (t (j z))⁻¹ by simp [t]).trans (congrArg Inv.inv ez)
  obtain ⟨k, hk, r, ar, nr, er⟩ := pole_order patch
  have ar' : Hol r (t x) := by rw [tz]; exact hol_iff.mpr ar
  refine ⟨k, hk, r ∘ t, ar'.comp _ ht.hol, by simpa only [Function.comp_apply, tz] using nr, ?_⟩
  have te := ht.hol.continuousAt.tendsto
  rw [tz] at te
  have hn := h.cover.cont.continuousAt
    (h.line.swap.affine_open.mem_nhds (h.line.nz (f x) hx))
  filter_upwards [jl, te.eventually (eventually_nhdsWithin_iff.mp er), hn] with y hy ey ay
  intro by'
  have ny : t y ≠ 0 := div_ne_zero by' ay
  have hyl : j ((b / a) (f y)) = y := hy
  simpa only [Function.comp_apply, t, hyl] using ey ny

end LocalModel

-- The two affine equations for the double cover have coordinates t,w.
-- The change t ↦ 1/t multiplies w by t^(-k).
structure Side (U : Set M) (t w : M → ℂ) : Prop where
  op : IsOpen U
  base : ∀ x ∈ U, Hol t x
  root : ∀ x ∈ U, Hol w x
  sep : ∀ x ∈ U, ∀ y ∈ U, t x = t y → w x = w y → x = y
  normal : ∀ x ∈ U, if w x = 0 then Parameter w x else Parameter t x

structure PairModel (U : Bool → Set M) (t w : Bool → M → ℂ) (k : ℕ) : Prop where
  pos : 0 < k
  side : ∀ i, Side (U i) (t i) (w i)
  cover : ∀ x, ∃ i, x ∈ U i
  overlap : ∀ i x, x ∈ U i → (x ∈ U (!i) ↔ t i x ≠ 0)
  flip : ∀ i x, x ∈ U i → t (!i) x = (t i x)⁻¹
  scale : ∀ i x, x ∈ U i → x ∈ U (!i) → w (!i) x = (t (!i) x) ^ k * w i x
  zero : ∃ x ∈ U false, w false x = 0

namespace LocalModel

variable [CompactSpace N]
variable {f : M → N} {a b : N → ℂ} {s : Finset ℂ} {w : M → ℂ}

omit [T2Space M] [CompactSpace M] in
omit [T2Space N] [CompactSpace N] in
lemma extension (h : LocalModel f a b s)
    (hw : ∀ l, b l ≠ 0 → Separates f (a / b) s w l) :
    ∃ (k : ℕ) (u : M → ℂ), s.card = 2 * k ∧
      (∀ x, a (f x) ≠ 0 → Hol u x) ∧
      (∀ x, b (f x) = 0 → u x ≠ 0) ∧
      (∀ x, b (f x) ≠ 0 → u x = ((b / a) (f x)) ^ k * w x) := by
  obtain ⟨l, hl⟩ := h.infinity
  obtain ⟨x, rfl⟩ := h.cover.onto l
  obtain ⟨k, hk, -⟩ := h.pole hw hl
  let t := (b / a) ∘ f
  have localR (y : M) : ∃ r : M → ℂ, b (f y) = 0 →
      Hol r y ∧ r y ≠ 0 ∧ ∀ᶠ z in 𝓝 y, b (f z) ≠ 0 → t z ^ k * w z = r z := by
    by_cases hy : b (f y) = 0
    · obtain ⟨n, hn, r, hr⟩ := h.pole hw hy
      have : n = k := Nat.eq_of_mul_eq_mul_left zero_lt_two (hn.symm.trans hk)
      subst n
      exact ⟨r, fun _ => hr⟩
    · exact ⟨w, fun e => (hy e).elim⟩
  choose r hr using localR
  let u := fun y => if b (f y) = 0 then r y y else t y ^ k * w y
  refine ⟨k, u, hk, ?_, fun y hy => by simpa only [u, if_pos hy] using (hr y hy).2.1,
    fun y hy => if_neg hy⟩
  intro y hy
  by_cases e : b (f y) = 0
  · obtain ⟨a', ha, hi⟩ := (h.infinity_parameter e).inj
    apply (hr y e).1.congr_of_eventuallyEq
    filter_upwards [ha, (hr y e).2.2] with z hz ez
    by_cases z0 : b (f z) = 0
    · have eq : z = y := hi hz (mem_of_mem_nhds ha) (by simp [z0, e])
      subst z
      exact if_pos e
    · exact (if_neg z0).trans (ez z0)
  · have ht : Hol t y := (h.line.swap.affine_parameter hy).hol.comp _ (h.cover.hol y)
    apply ((ht.pow k).mul ((hw _ e).1 y rfl).1).congr_of_eventuallyEq
    filter_upwards [h.cover.cont.continuousAt (h.line.affine_open.mem_nhds e)] with z hz
    exact if_neg hz

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [CompactSpace M] in
omit [T2Space N] [CompactSpace N] in
lemma distinct_poles (h : LocalModel f a b s)
    (hw : ∀ l, b l ≠ 0 → Separates f (a / b) s w l)
    {u : M → ℂ} {k : ℕ} (hu : ∀ x, a (f x) ≠ 0 → Hol u x)
    (hn : ∀ x, b (f x) = 0 → u x ≠ 0)
    (he : ∀ x, b (f x) ≠ 0 → u x = ((b / a) (f x)) ^ k * w x)
    {x y : M} (hx : b (f x) = 0) (hy : b (f y) = 0) (e : u x = u y) : x = y := by
  by_contra ne
  have fe : f x = f y := h.line.sep _ _ (by rw [hx, hy, mul_zero, mul_zero])
  have nx : u x + u y ≠ 0 := by
    rw [← e, ← two_mul]
    exact mul_ne_zero two_ne_zero (hn x hx)
  have c : ContinuousAt (fun z : M × M => u z.1 + u z.2) (x, y) :=
    ((hu x (h.line.nz _ hx)).continuousAt.comp continuousAt_fst).add
      ((hu y (h.line.nz _ hy)).continuousAt.comp continuousAt_snd)
  obtain ⟨a', ha, b', hb, sub⟩ := mem_nhds_prod_iff.mp (c.eventually_ne nx)
  obtain ⟨p, q, hp, hq, dis⟩ := t2_separation_nhds ne
  have left := h.cover.op.image_mem_nhds (inter_mem ha hp)
  have right := h.cover.op.image_mem_nhds (inter_mem hb hq)
  rw [← fe] at right
  have ht := h.line.swap.affine_parameter (h.line.nz _ hx)
  have ev : ∀ᶠ z in 𝓝 ((b / a) (f x)), ∃ l, l ∈ f '' (a' ∩ p) ∧
      l ∈ f '' (b' ∩ q) ∧ (b / a) l = z := by
    rw [← ht.map_eq, eventually_map]
    filter_upwards [left, right] with l hl hr
    exact ⟨l, hl, hr, rfl⟩
  simp only [Pi.div_apply, hx, zero_div] at ev
  obtain ⟨z, ⟨l, ⟨m, hm, em⟩, ⟨n, hn', en⟩, ez⟩, nz⟩ := ((ev.filter_mono
    (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))).and self_mem_nhdsWithin).exists
  have bl : b l ≠ 0 := fun e' => nz (ez.symm.trans (by rw [e', zero_div]))
  have nm : m ≠ n := fun t => Set.disjoint_left.mp dis hm.2 (t.symm ▸ hn'.2)
  have a1 := hw l bl
  have neg : w m = -w n := (sq_eq_sq_iff_eq_or_eq_neg.mp
    ((a1.1 m em).2.trans (a1.1 n en).2.symm)).resolve_left (fun t => nm (a1.2 em en t))
  have neq : u m + u n ≠ 0 := sub (show (m, n) ∈ a' ×ˢ b' from ⟨hm.1, hn'.1⟩)
  apply neq
  rw [he m (by rwa [em]), he n (by rwa [en]), em, en, neg, mul_neg, neg_add_cancel]

omit [T2Space M] [CompactSpace M] in
omit [T2Space N] [CompactSpace N] in
lemma affine_side (h : LocalModel f a b s)
    (hw : ∀ l, b l ≠ 0 → Separates f (a / b) s w l) :
    Side {x | b (f x) ≠ 0} ((a / b) ∘ f) w := by
  let t := (a / b) ∘ f
  have ht (x) (hx : b (f x) ≠ 0) : Hol t x :=
    (h.line.affine_parameter hx).hol.comp _ (h.cover.hol x)
  have sep (x) (hx : b (f x) ≠ 0) (y) (hy : b (f y) ≠ 0)
      (eq : t x = t y) (e : w x = w y) : x = y :=
    (hw _ hx).2 rfl (h.line.affine_inj hy hx eq.symm) e
  have op : IsOpen {x | b (f x) ≠ 0} := h.line.affine_open.preimage h.cover.cont
  refine ⟨op, ht, fun x hx => ((hw _ hx).1 x rfl).1, sep, ?_⟩
  intro x hx
  have ws : w x ^ 2 = poly s (t x) := ((hw _ hx).1 x rfl).2
  split
  next e =>
    have mem : t x ∈ s := Classical.byContradiction fun ne =>
      poly_ne ne (ws.symm.trans (by rw [e, zero_pow two_ne_zero]))
    have reg : Regular (poly s) (t x) := by
      let q := poly (s.erase (t x))
      have hq := poly_analytic (s.erase (t x)) (t x)
      have dn : deriv (poly s) (t x) ≠ 0 := by
        have eq : poly s = fun z => (z - t x) * q z :=
          funext fun z => (s.mul_prod_erase (fun c => z - c) mem).symm
        rw [eq, (((hasDerivAt_id' (t x)).sub_const (t x)).fun_mul
          hq.differentiableAt.hasDerivAt).deriv]
        simpa using (poly_ne (s := s.erase (t x)) (z := t x) (by simp))
      exact (parameter_of_deriv (poly_analytic s _) dn).inj
    obtain ⟨v, hv, hi⟩ := reg
    apply parameter_of_inj ((hw _ hx).1 x rfl).1 (inter_mem (op.mem_nhds hx)
      ((ht x hx).continuousAt hv))
    intro y hy z hz ey
    apply sep _ hy.1 _ hz.1 _ ey
    exact hi hy.2 hz.2 (((hw _ hy.1).1 y rfl).2.symm.trans
      ((congrArg (· ^ 2) ey).trans ((hw _ hz.1).1 z rfl).2))
  next e =>
    have nr : Regular f x := by
      by_contra n
      have mem := (h.branch x hx).mpr n
      have zero : poly s (t x) = 0 :=
        Finset.prod_eq_zero mem (sub_self (t x))
      exact pow_ne_zero 2 e (ws.trans zero)
    obtain ⟨v, hv, hi⟩ := nr
    apply parameter_of_inj (ht x hx) (inter_mem (op.mem_nhds hx) hv)
    exact fun _ hy _ hz eq => hi hy.2 hz.2 (h.line.affine_inj hy.1 hz.1 eq)

end LocalModel

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma Parameter.inv {t : M → ℂ} {x} (h : Parameter t x) (ne : t x ≠ 0) :
    Parameter (fun y => (t y)⁻¹) x := by
  have p : Parameter (Inv.inv : ℂ → ℂ) (t x) :=
    ⟨hol_iff.mpr (analyticAt_inv ne), Inv.inv, hol_iff.mpr (analyticAt_inv (inv_ne_zero ne)),
      Eventually.of_forall inv_inv, Eventually.of_forall inv_inv⟩
  exact p.comp h

omit [T2Space M] [CompactSpace M] in
lemma parameter_mul_unit {w g u : M → ℂ} {x : M} (hp : Parameter w x) (hz : w x = 0)
    (hg : Hol g x) (hn : g x ≠ 0) (hu : Hol u x)
    (he : ∀ᶠ y in 𝓝 x, u y = g y * w y) : Parameter u x := by
  obtain ⟨j, hj, hl, hr⟩ := hp.inverse
  have jx := hl.self_of_nhds
  have ha := hol_iff.mp ((show Hol g (j (w x)) by rwa [jx]).comp (f := j) (w x) hj)
  have p : Parameter (fun z => g (j z) * z) (w x) := by
    refine parameter_of_deriv (f := fun z => g (j z) * z) (ha.mul analyticAt_id) ?_
    change deriv (fun i => (g ∘ j) i * i) (w x) ≠ 0
    rw [(ha.differentiableAt.hasDerivAt.fun_mul (hasDerivAt_id' (w x))).deriv]
    have hzero : deriv (g ∘ j) (w x) * w x = 0 := by rw [hz, mul_zero]
    rw [hzero, zero_add, Function.comp_apply, jx, mul_one]
    exact hn
  obtain ⟨s, hs, hi⟩ := (p.comp hp).inj
  apply parameter_of_inj hu (inter_mem hs (inter_mem hl he))
  intro y hy z hz' e
  apply hi hy.1 hz'.1
  have hyl : j (w y) = y := hy.2.1
  have hzl : j (w z) = z := hz'.2.1
  simp only [Function.comp_apply, hyl, hzl]
  exact hy.2.2.symm.trans (e.trans hz'.2.2)

lemma LocalModel.toPair [PreconnectedSpace M] [CompactSpace N] {f : M → N} {a b : N → ℂ}
    {s : Finset ℂ} (h : LocalModel f a b s) :
    ∃ (U : Bool → Set M) (t w : Bool → M → ℂ) (k : ℕ), PairModel U t w k := by
  obtain ⟨w, hw⟩ := h.global_root
  obtain ⟨k, u, hk, hu, hn, he⟩ := h.extension hw
  have first := h.affine_side hw
  have pos : 0 < k := by
    by_contra! le
    have kz := Nat.eq_zero_of_le_zero le
    have hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω u := by
      intro x
      by_cases hx : a (f x) = 0
      · have hb : b (f x) ≠ 0 := fun e => h.line.nz _ e hx
        apply (first.root x hb).congr_of_eventuallyEq
        filter_upwards [first.op.eventually_mem hb] with y hy
        rw [he y hy, kz, pow_zero, one_mul]
      · exact hu x hx
    have eq := (hol.mdifferentiable (by simp)).apply_eq_of_compactSpace
    have empty : s = ∅ := Finset.card_eq_zero.mp (by rw [hk, kz, mul_zero])
    obtain ⟨l, hl, -⟩ := h.affine 0
    obtain ⟨x, rfl⟩ := h.cover.onto l
    have sing : Single f x := by
      intro y ey
      have e := eq y x
      rw [he y (by rwa [ey]), he x hl, kz, pow_zero, pow_zero, one_mul, one_mul] at e
      exact (hw _ hl).2 ey rfl e
    have bad := (single_iff_branch h.cover.hol h.cover.op h.cover.fin h.cover.deg
      h.cover.noninj x).mp sing
    exact False.elim (by simpa [empty] using (h.branch x hl).mpr bad)
  let U : Bool → Set M := fun i => if i then {x | a (f x) ≠ 0} else {x | b (f x) ≠ 0}
  let t : Bool → M → ℂ := fun i => if i then (b / a) ∘ f else (a / b) ∘ f
  let W : Bool → M → ℂ := fun i => if i then u else w
  have second : Side (U true) (t true) u := by
    refine ⟨h.line.swap.affine_open.preimage h.cover.cont,
      fun x hx => (h.line.swap.affine_parameter hx).hol.comp _ (h.cover.hol x), hu, ?_, ?_⟩
    · intro x hx y hy et ew
      change a (f x) ≠ 0 at hx
      change a (f y) ≠ 0 at hy
      have eq : f x = f y := h.line.swap.affine_inj hx hy et
      by_cases bx : b (f x) = 0
      · exact h.distinct_poles hw hu hn he bx (by rwa [← eq]) ew
      have by' : b (f y) ≠ 0 := by rwa [← eq]
      rw [he x bx, he y by', ← eq] at ew
      exact (hw _ bx).2 rfl eq.symm (mul_left_cancel₀ (pow_ne_zero k (div_ne_zero bx hx)) ew)
    · intro x hx
      change a (f x) ≠ 0 at hx
      by_cases bx : b (f x) = 0
      · rw [if_neg (hn x bx)]
        exact h.infinity_parameter bx
      have ne : (b / a) (f x) ≠ 0 := div_ne_zero bx hx
      have eq : u x = 0 ↔ w x = 0 := by
        rw [he x bx, mul_eq_zero, or_iff_right (pow_ne_zero k ne)]
      have normal := first.normal x bx
      by_cases wz : w x = 0
      · rw [if_pos (eq.mpr wz)]
        rw [if_pos wz] at normal
        have g : Hol (fun y => ((b / a) (f y)) ^ k) x :=
          ((h.line.swap.affine_parameter hx).hol.comp _ (h.cover.hol x)).pow k
        exact parameter_mul_unit normal wz g (pow_ne_zero k ne) (hu x hx)
          ((first.op.eventually_mem bx).mono fun y hy => he y hy)
      · rw [if_neg (mt eq.mp wz)]
        rw [if_neg wz] at normal
        have pa := normal.inv (div_ne_zero hx bx)
        simpa only [t, if_true, Function.comp_def, Pi.div_apply, inv_div] using pa
  refine ⟨U, t, W, k, pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _)
    · exact first
    · exact second
  · intro x
    by_cases hx : b (f x) = 0
    · exact ⟨true, h.line.nz _ hx⟩
    · exact ⟨false, hx⟩
  · rintro (_ | _) x hx
    · change a (f x) ≠ 0 ↔ a (f x) / b (f x) ≠ 0
      exact ⟨fun ne => div_ne_zero ne hx, fun ne e => ne (by rw [e, zero_div])⟩
    · change b (f x) ≠ 0 ↔ b (f x) / a (f x) ≠ 0
      exact ⟨fun ne => div_ne_zero ne hx, fun ne e => ne (by rw [e, zero_div])⟩
  · rintro (_ | _) x hx <;> simp [t]
  · rintro (_ | _) x hx hy
    · exact he x hx
    · change a (f x) ≠ 0 at hx
      change b (f x) ≠ 0 at hy
      change w x = ((a / b) (f x)) ^ k * u x
      rw [he x hy, ← mul_assoc, ← mul_pow, Pi.div_apply, Pi.div_apply,
        div_mul_div_cancel₀ hy, div_self hx, one_pow, one_mul]
  · obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hk]; positivity)
    obtain ⟨l, hl, el⟩ := h.affine c
    obtain ⟨x, rfl⟩ := h.cover.onto l
    have zero := ((hw _ hl).1 x rfl).2
    rw [el, show poly s c = 0 from Finset.prod_eq_zero hc (sub_self c)] at zero
    exact ⟨x, hl, eq_zero_of_pow_eq_zero zero⟩

section Cyclic

variable {U : Bool → Set M} {t w : Bool → M → ℂ} {k : ℕ}

-- Take a k-th root Z of w in each chart. Thus Z^(2k) is the product
-- of the branch factors and Z transforms as a plane coordinate. Storing
-- the point of the original curve gives the projection without a lift.
structure Point (U : Bool → Set M) (t w : Bool → M → ℂ) (k : ℕ) where
  x : M
  z : Bool → ℂ
  pow : ∀ i, x ∈ U i → z i ^ k = w i x
  off : ∀ i, x ∉ U i → z i = 0
  flip : ∀ i, x ∈ U i → x ∈ U (!i) → z (!i) = t (!i) x * z i

namespace Point

lemma bool_other {i j : Bool} (ne : j ≠ i) : j = !i := by
  revert ne
  cases i <;> cases j <;> decide

omit [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma unique {p q : Point U t w k} {i : Bool}
    (hp : p.x ∈ U i) (e : p.x = q.x) (hz : p.z i = q.z i) : p = q := by
  cases p with
  | mk x z h r f =>
    cases q with
    | mk y u h' r' f' =>
      change x = y at e
      subst y
      change x ∈ U i at hp
      change z i = u i at hz
      have : z = u := by
        funext j
        by_cases a : j = i
        · rwa [a]
        have b : j = !i := bool_other a
        rw [b]
        by_cases c : x ∈ U (!i)
        · rw [f i hp c, f' i hp c, hz]
        · rw [r _ c, r' _ c]
      subst u
      rfl

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma make (h : PairModel U t w k) {i : Bool} {x : M} {z : ℂ}
    (hx : x ∈ U i) (hz : z ^ k = w i x) :
    ∃ p : Point U t w k, p.x = x ∧ p.z i = z := by
  let Z := fun j => if j = i then z else if x ∈ U j then t j x * z else 0
  have base : Z i = z := if_pos rfl
  have opp (hy : x ∈ U (!i)) : Z (!i) = t (!i) x * z := by
    have ne : (!i) ≠ i := by cases i <;> decide
    simp only [Z, if_neg ne, if_pos hy]
  have cases' (j : Bool) : j = i ∨ j = !i := by cases i <;> cases j <;> decide
  refine ⟨⟨x, Z, ?_, ?_, ?_⟩, rfl, base⟩
  · intro j hy
    rcases cases' j with e | e
    · rwa [e, base]
    · subst j
      rw [opp hy, mul_pow, hz, h.scale i x hx hy]
  · intro j hy
    have ne : j ≠ i := fun e => hy (e.symm ▸ hx)
    simp [Z, ne, hy]
  · intro j hj hj'
    rcases cases' j with e | e
    · subst j
      rw [opp hj', base]
    · subst j
      rw [Bool.not_not, base, opp hj, h.flip i x hx, mul_inv_cancel_left₀
        ((h.overlap i x hx).mp hj)]

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma onto (h : PairModel U t w k) :
    Function.Surjective (Point.x : Point U t w k → M) := by
  intro x
  obtain ⟨i, hi⟩ := h.cover x
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w i x) h.pos
  obtain ⟨p, hp, -⟩ := make h hi hz
  exact ⟨p, hp⟩

def basic (U : Bool → Set M) (t w : Bool → M → ℂ) (k : ℕ) :
    Set (Set (Point U t w k)) :=
  {s | (∃ a : Set M, IsOpen a ∧ s = Point.x ⁻¹' a) ∨
    ∃ i, ∃ a : Set ℂ, IsOpen a ∧ s = {p | p.x ∈ U i ∧ p.z i ∈ a}}

instance topology : TopologicalSpace (Point U t w k) :=
  TopologicalSpace.generateFrom (basic U t w k)

omit [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma cont : Continuous (Point.x : Point U t w k → M) :=
  continuous_def.mpr fun a ha => TopologicalSpace.isOpen_generateFrom_of_mem
    (show Point.x ⁻¹' a ∈ basic U t w k from Or.inl ⟨a, ha, rfl⟩)

omit [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma contZ {p : Point U t w k} {i : Bool} (hp : p.x ∈ U i) :
    ContinuousAt (fun q : Point U t w k => q.z i) p := by
  refine tendsto_def.mpr fun s hs => ?_
  obtain ⟨v, hv, ov, pv⟩ := _root_.mem_nhds_iff.mp hs
  have op : IsOpen {q : Point U t w k | q.x ∈ U i ∧ q.z i ∈ v} :=
    TopologicalSpace.isOpen_generateFrom_of_mem
      (g := basic U t w k) (Or.inr ⟨i, v, ov, rfl⟩)
  exact mem_of_superset (op.mem_nhds ⟨hp, pv⟩) fun _ h => hv h.2

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma converge (h : PairModel U t w k) {A : Type} {l : Filter A} {g : A → Point U t w k}
    {p : Point U t w k} {i} (hp : p.x ∈ U i)
    (hx : Tendsto (fun y => (g y).x) l (𝓝 p.x))
    (hz : Tendsto (fun y => (g y).z i) l (𝓝 (p.z i))) : Tendsto g l (𝓝 p) := by
  apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
  rintro s (⟨a, ha, rfl⟩ | ⟨j, a, ha, rfl⟩) hs
  · exact hx (ha.mem_nhds hs)
  · have hj : p.x ∈ U j := hs.1
    have ht : Tendsto (fun y => (g y).z j) l (𝓝 (p.z j)) := by
      by_cases e : j = i
      · rwa [e]
      have b : j = !i := bool_other e
      subst j
      rw [p.flip i hp hj]
      apply (((h.side (!i)).base _ hj).continuousAt.tendsto.comp hx |>.mul hz).congr'
      filter_upwards [hx ((h.side i).op.mem_nhds hp), hx ((h.side (!i)).op.mem_nhds hj)]
        with y hy hy'
      exact ((g y).flip i hy hy').symm
    exact inter_mem (hx ((h.side j).op.mem_nhds hj)) (ht (ha.mem_nhds hs.2))

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [CompactSpace M] in
lemma hausdorff (h : PairModel U t w k) : T2Space (Point U t w k) := by
  apply t2Space_iff_nhds.mpr
  intro p q ne
  by_cases eq : p.x = q.x
  · obtain ⟨i, hp⟩ := h.cover p.x
    have hq : q.x ∈ U i := eq ▸ hp
    obtain ⟨a, b, ha, hb, hd⟩ :=
      t2_separation_nhds (show p.z i ≠ q.z i from fun e => ne (unique hp eq e))
    exact ⟨_, contZ hp ha, _, contZ hq hb, hd.preimage _⟩
  · obtain ⟨a, b, ha, hb, hd⟩ := t2_separation_nhds eq
    exact ⟨_, cont.continuousAt (x := p) ha, _, cont.continuousAt (x := q) hb, hd.preimage _⟩

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
lemma compact (h : PairModel U t w k) : CompactSpace (Point U t w k) := by
  constructor
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro F _
  let x := (F.map Point.x).lim
  have hx : Tendsto Point.x (F : Filter (Point U t w k)) (𝓝 x) := (F.map Point.x).le_nhds_lim
  obtain ⟨i, hi⟩ := h.cover x
  have hu := hx.eventually ((h.side i).op.eventually_mem hi)
  have hw := ((h.side i).root x hi).continuousAt.tendsto.comp hx
  have eq : (fun p : Point U t w k => w i p.x) =ᶠ[(F : Filter (Point U t w k))]
      fun p => p.z i ^ k := hu.mono fun p hp => (p.pow i hp).symm
  have ht : Tendsto (fun p : Point U t w k => p.z i ^ k) (F : Filter (Point U t w k))
      (𝓝 (w i x)) := hw.congr' eq
  let R := ‖w i x‖ + 1
  let Z := fun p : Point U t w k => p.z i
  have bound : closedBall (0 : ℂ) R ∈ F.map Z := by
    apply Ultrafilter.mem_map.mpr
    have lt : ‖w i x‖ < R := lt_add_one _
    filter_upwards [ht.norm.eventually (eventually_lt_nhds lt)] with p hp
    change dist (p.z i) 0 ≤ R
    rw [dist_zero_right]
    change ‖p.z i ^ k‖ < R at hp
    rw [norm_pow] at hp
    rcases le_total 1 ‖p.z i‖ with hl | hl
    · exact (le_self_pow₀ hl h.pos.ne').trans hp.le
    · exact hl.trans (le_add_of_nonneg_left (norm_nonneg _))
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) R).ultrafilter_le_nhds' (F.map Z) bound
  have tz : Tendsto Z (F : Filter (Point U t w k)) (𝓝 z) := hz
  have ez : z ^ k = w i x := tendsto_nhds_unique (tz.pow k) ht
  obtain ⟨p, px, pz⟩ := make h hi ez
  refine ⟨p, mem_univ p, ?_⟩
  have g : Tendsto id (F : Filter (Point U t w k)) (𝓝 p) :=
    converge h (i := i) (by rwa [px]) (by rw [px]; exact hx) (by rw [pz]; exact tz)
  simpa only [Tendsto, map_id] using g

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma open_proj (h : PairModel U t w k) :
    IsOpenMap (Point.x : Point U t w k → M) := by
  refine isOpenMap_iff_nhds_le.mpr fun p => ?_
  intro s hs
  obtain ⟨i, hi⟩ := h.cover p.x
  let g := fun q : Point U t w k => (q.x, q.z i)
  let l := comap g (𝓝 (p.x, p.z i))
  have tg : Tendsto g l (𝓝 (p.x, p.z i)) := tendsto_comap
  have hl : Tendsto id l (𝓝 p) := converge h hi tg.fst_nhds tg.snd_nhds
  have mem : Point.x ⁻¹' s ∈ l := hl (mem_map.mp hs)
  obtain ⟨v, hv, sub⟩ := mem_comap.mp mem
  obtain ⟨a, ha, b, hb, ab⟩ := mem_nhds_prod_iff.mp hv
  let : NeZero k := ⟨h.pos.ne'⟩
  have hb' := (Complex.isOpenQuotientMap_pow k).isOpenMap.image_mem_nhds hb
  change (fun z : ℂ => z ^ k) '' b ∈ 𝓝 (p.z i ^ k) at hb'
  rw [p.pow i hi] at hb'
  filter_upwards [ha, (h.side i).op.mem_nhds hi, ((h.side i).root _ hi).continuousAt hb']
    with y hy yu yb
  obtain ⟨z, hz, ez⟩ := yb
  obtain ⟨q, eq, eq'⟩ := make h yu ez
  have mem' : g q ∈ a ×ˢ b := by
    change q.x ∈ a ∧ q.z i ∈ b
    exact ⟨by rw [eq]; exact hy, by rw [eq']; exact hz⟩
  have qx : q.x ∈ s := sub (ab mem')
  rwa [eq] at qx

-- Every nonempty clopen set projects onto the base and therefore contains
-- the unique point above a zero of w.
omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
lemma connected [ConnectedSpace M] (h : PairModel U t w k) :
    ConnectedSpace (Point U t w k) := by
  let := compact h
  obtain ⟨y, hy, zero⟩ := h.zero
  obtain ⟨p, hp⟩ := onto h y
  have only (q : Point U t w k) (hq : q.x = y) : q = p := by
    have z (d : Point U t w k) (e : d.x = y) : d.z false = 0 :=
      eq_zero_of_pow_eq_zero ((d.pow false (by rwa [e])).trans (by rwa [e]))
    exact unique (i := false) (by rwa [hq]) (hq.trans hp.symm) ((z q hq).trans (z p hp).symm)
  have hit (s : Set (Point U t w k)) (hs : IsClopen s) (sn : s.Nonempty) : p ∈ s := by
    have cl : IsClopen (Point.x '' s) :=
      ⟨cont.isClosedMap _ hs.isClosed, open_proj h _ hs.isOpen⟩
    obtain ⟨q, hq, eq⟩ : y ∈ Point.x '' s := by
      rw [cl.eq_univ (sn.image Point.x)]
      trivial
    rwa [← only q eq]
  have pc : PreconnectedSpace (Point U t w k) := by
    rw [preconnectedSpace_iff_clopen]
    intro s hs
    by_cases e : s.Nonempty
    · right
      apply eq_univ_of_forall
      intro q
      by_contra nq
      exact hit _ hs.compl ⟨q, nq⟩ (hit _ hs e)
    · exact Or.inl (not_nonempty_iff_eq_empty.mp e)
  exact { toPreconnectedSpace := pc, toNonempty := ⟨p⟩ }

def coord (i : Bool) (c : Bool) (p : Point U t w k) : ℂ :=
  if c then p.z i else t i p.x

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma coord_cont {p : Point U t w k} {i} (h : PairModel U t w k)
    (hi : p.x ∈ U i) (c : Bool) : ContinuousAt (coord i c) p := by
  cases c
  · exact ((h.side i).base p.x hi).continuousAt.comp cont.continuousAt
  · exact contZ hi

-- Use Z as local parameter above a zero and the base coordinate elsewhere.
omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma lift_coordinates (h : PairModel U t w k) (p : Point U t w k)
    {i} (hi : p.x ∈ U i) :
    ∃ (c : Bool) (B : ℂ → M) (Z : ℂ → ℂ),
      let a := coord i c p
      Hol B a ∧ Hol Z a ∧ B a = p.x ∧ Z a = p.z i ∧
      (∀ᶠ y in 𝓝 a, B y ∈ U i ∧ Z y ^ k = w i (B y) ∧
        (if c then Z y else t i (B y)) = y) ∧
      ∀ᶠ q in 𝓝 p, B (coord i c q) = q.x ∧ Z (coord i c q) = q.z i := by
  have normal := (h.side i).normal _ hi
  by_cases e : w i p.x = 0
  · rw [if_pos e] at normal
    obtain ⟨v, hv, hl, hr⟩ := normal.inverse
    let B := fun z : ℂ => v (z ^ k)
    have ep := p.pow i hi
    have hv' : Hol v (p.z i ^ k) := by rwa [ep]
    have hpow : Hol (fun z : ℂ => z ^ k) (p.z i) := hol_iff.mpr (analyticAt_id.pow k)
    have hb : Hol B (p.z i) := hv'.comp (p.z i) hpow
    have be : B (p.z i) = p.x := by unfold B; rw [ep, hl.self_of_nhds]
    refine ⟨true, B, id, hb, contMDiffAt_id, be, rfl, ?_, ?_⟩
    · have ht := hb.continuousAt.tendsto
      rw [be] at ht
      have hk : Tendsto (fun z : ℂ => z ^ k) (𝓝 (p.z i)) (𝓝 (w i p.x)) := by
        rw [← ep]
        exact continuousAt_id.pow k
      filter_upwards [ht ((h.side i).op.mem_nhds hi), hk.eventually hr] with z hz ez
      exact ⟨hz, ez.symm, rfl⟩
    · filter_upwards [cont.continuousAt.eventually hl, cont.continuousAt
        (x := p) ((h.side i).op.mem_nhds hi)] with q hq qu
      exact ⟨(congrArg v (q.pow i qu)).trans hq, rfl⟩
  · rw [if_neg e] at normal
    have nz : p.z i ≠ 0 := fun z => e ((p.pow i hi).symm.trans
      (by rw [z, zero_pow h.pos.ne']))
    obtain ⟨B, hb, bl, br⟩ := normal.inverse
    obtain ⟨r, hr, rl, rr⟩ := (power_parameter h.pos nz).inverse
    let a := t i p.x
    have be : B a = p.x := bl.self_of_nhds
    have bu : B a ∈ U i := by rwa [be]
    let F := w i ∘ B
    have hf : Hol F a := ((h.side i).root _ bu).comp a hb
    have fe : F a = p.z i ^ k := by rw [show F a = w i (B a) from rfl, be, p.pow i hi]
    have ht := hb.continuousAt.tendsto
    rw [bl.self_of_nhds] at ht
    have tf := hf.continuousAt.tendsto
    rw [fe] at tf
    have ha : Hol r (F a) := by rw [fe]; exact hr
    refine ⟨false, B, r ∘ F, hb, ha.comp _ hf, be, (congrArg r fe).trans rl.self_of_nhds,
      ?_, ?_⟩
    · filter_upwards [ht ((h.side i).op.mem_nhds hi), tf.eventually rr, br] with z hz ez bz
      exact ⟨hz, ez, bz⟩
    · filter_upwards [cont.continuousAt.eventually bl, cont.continuousAt (x := p)
        ((h.side i).op.mem_nhds hi), (contZ hi).eventually rl] with q bq qu rq
      refine ⟨bq, ?_⟩
      change r (w i (B (t i q.x))) = q.z i
      rw [bq, ← q.pow i qu]
      exact rq

structure Good (e : OpenPartialHomeomorph (Point U t w k) ℂ) (i c : Bool) : Prop where
  side : ∀ p ∈ e.source, p.x ∈ U i
  toFun : ∀ p, e p = coord i c p
  base : ∀ z ∈ e.target, Hol (Point.x ∘ e.symm) z
  root : ∀ z ∈ e.target, Hol (fun y => (e.symm y).z i) z

omit [T2Space M] [CompactSpace M] in
lemma chart_exists (h : PairModel U t w k) (p : Point U t w k) :
    ∃ (e : OpenPartialHomeomorph (Point U t w k) ℂ) (i c : Bool),
      p ∈ e.source ∧ Good e i c := by
  obtain ⟨i, hi⟩ := h.cover p.x
  obtain ⟨c, B, Z, hb, hz, be, ze, he, hl⟩ := lift_coordinates h p hi
  let C : Point U t w k → ℂ := coord i c
  let a := C p
  let R := fun y => B y ∈ U i ∧ Z y ^ k = w i (B y)
  have chooseF (y : ℂ) : ∃ q : Point U t w k, R y → q.x = B y ∧ q.z i = Z y := by
    by_cases hy : R y
    · obtain ⟨q, hq⟩ := make h hy.1 hy.2
      exact ⟨q, fun _ => hq⟩
    · exact ⟨p, fun e => (hy e).elim⟩
  choose F hF using chooseF
  have inv : ∀ᶠ y in 𝓝 a, (F y).x = B y ∧ (F y).z i = Z y ∧ C (F y) = y := by
    filter_upwards [he] with y hy
    obtain ⟨b, z⟩ := hF y ⟨hy.1, hy.2.1⟩
    refine ⟨b, z, ?_⟩
    unfold C coord
    rw [b, z]
    exact hy.2.2
  have fp : F a = p := (unique hi
    (inv.self_of_nhds.1.trans be).symm (inv.self_of_nhds.2.1.trans ze).symm).symm
  have cp : ContinuousAt C p := coord_cont h hi c
  have left : ∀ᶠ q in 𝓝 p, q.x ∈ U i ∧ F (C q) = q := by
    filter_upwards [hl, cp.eventually inv, cont.continuousAt (x := p)
      ((h.side i).op.mem_nhds hi)] with q eq e hq
    exact ⟨hq, (unique hq (e.1.trans eq.1).symm (e.2.1.trans eq.2).symm).symm⟩
  obtain ⟨s, hs, os, ps⟩ := mem_nhds_iff.mp left
  have info : ∀ᶠ y in 𝓝 a, Hol (Point.x ∘ F) y ∧ Hol (fun z => (F z).z i) y ∧
      ContinuousAt F y ∧ C (F y) = y := by
    filter_upwards [eventually_eventually_nhds.mpr inv, he,
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hb,
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hz] with y eq ey by' zy
    have by'' : Hol (Point.x ∘ F) y :=
      by'.congr_of_eventuallyEq (eq.mono fun _ e => e.1)
    have zy' : Hol (fun z => (F z).z i) y :=
      zy.congr_of_eventuallyEq (eq.mono fun _ e => e.2.1)
    have fy : (F y).x ∈ U i := by rw [eq.self_of_nhds.1]; exact ey.1
    exact ⟨by'', zy', converge h fy by''.continuousAt zy'.continuousAt, eq.self_of_nhds.2.2⟩
  have ft := info.self_of_nhds.2.2.1.tendsto
  rw [fp] at ft
  obtain ⟨v, hv, ov, av⟩ := _root_.mem_nhds_iff.mp (info.and (ft.eventually (os.eventually_mem ps)))
  have open' : IsOpen (s ∩ C ⁻¹' v) := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨qs, qv⟩
    exact inter_mem (os.mem_nhds qs) ((coord_cont h (hs qs).1 c) (ov.mem_nhds qv))
  let e : OpenPartialHomeomorph (Point U t w k) ℂ :=
    { toFun := C
      invFun := F
      source := s ∩ C ⁻¹' v
      target := v
      map_source' := fun _ hq => hq.2
      map_target' := fun y hy => ⟨(hv hy).2, (show C (F y) ∈ v by rwa [(hv hy).1.2.2.2])⟩
      left_inv' := fun _ hq => (hs hq.1).2
      right_inv' := fun _ hy => (hv hy).1.2.2.2
      continuousOn_toFun := fun _ hq => (coord_cont h (hs hq.1).1 c).continuousWithinAt
      continuousOn_invFun := fun _ hy => (hv hy).1.2.2.1.continuousWithinAt
      open_source := open'
      open_target := ov }
  exact ⟨e, i, c, ⟨ps, av⟩, fun _ hq => (hs hq.1).1, fun _ => rfl,
    fun _ hy => (hv hy).1.1, fun _ hy => (hv hy).1.2.1⟩

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma Good.other (h : PairModel U t w k)
    {e : OpenPartialHomeomorph (Point U t w k) ℂ} {i c : Bool} (he : Good e i c)
    {y : ℂ} (hy : y ∈ e.target) {j} (hj : (e.symm y).x ∈ U j) :
    Hol (fun z => (e.symm z).z j) y := by
  by_cases eq : j = i
  · rw [eq]
    exact he.root _ hy
  have opposite : j = !i := bool_other eq
  subst j
  have b : Hol (fun z : ℂ => (e.symm z).x) y := he.base _ hy
  have hc : Hol (fun z : ℂ => t (!i) ((e.symm z).x)) y :=
    ((h.side (!i)).base _ hj).comp y b
  have hr : Hol (fun z : ℂ => (e.symm z).z i) y := he.root _ hy
  refine (hc.mul hr).congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.eventually_mem hy, b.continuousAt
    ((h.side (!i)).op.mem_nhds hj)] with z hz hz'
  exact (e.symm z).flip i (he.side _ (e.map_target hz)) hz'

omit [T2Space M] [CompactSpace M] in
lemma charts (h : PairModel U t w k) :
    ∃ C : ChartedSpace ℂ (Point U t w k),
      letI := C
      IsManifold 𝓘(ℂ, ℂ) ω (Point U t w k) ∧
        ∀ p : Point U t w k, ∃ i c, Good (chartAt ℂ p) i c := by
  choose E I J hE hG using chart_exists h
  let C : ChartedSpace ℂ (Point U t w k) :=
    { atlas := range E
      chartAt := E
      mem_chart_source := hE
      chart_mem_atlas := fun p => ⟨p, rfl⟩ }
  let := C
  refine ⟨C, ?_, fun p => ⟨I p, J p, hG p⟩⟩
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ range E at he
  change e' ∈ range E at he'
  obtain ⟨p, rfl⟩ := he
  obtain ⟨q, rfl⟩ := he'
  intro z hz
  have hz' : z ∈ (E p).target ∧ (E p).symm z ∈ (E q).source := hz.1
  have hy := (hG q).side _ hz'.2
  have a : Hol (fun y => E q ((E p).symm y)) z := by
    cases ec : J q
    · simp only [(hG q).toFun, coord, ec, Bool.false_eq_true, if_false]
      have hp' : Hol (fun y : ℂ => ((E p).symm y).x) z := (hG p).base _ hz'.1
      have hcomp : Hol (fun y : ℂ => t (I q) ((E p).symm y).x) z :=
        ((h.side (I q)).base _ hy).comp z hp'
      exact hcomp
    · simp only [(hG q).toFun, coord, ec, if_true]
      exact (hG p).other h hz'.1 hy
  exact (hol_iff.mp a).contDiffAt.contDiffWithinAt

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma smooth [ChartedSpace ℂ (Point U t w k)] [IsManifold 𝓘(ℂ, ℂ) ω (Point U t w k)]
    (h : PairModel U t w k)
    (hg : ∀ p : Point U t w k, ∃ i c, Good (chartAt ℂ p) i c) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Point.x : Point U t w k → M) ∧
    ∀ (p : Point U t w k) i, p.x ∈ U i → Hol (fun q : Point U t w k => q.z i) p := by
  constructor
  · intro p
    obtain ⟨i, c, he⟩ := hg p
    rw [contMDiffAt_iff_source, ModelWithCorners.Boundaryless.range_eq_univ,
      contMDiffWithinAt_univ]
    exact he.base _ (mem_chart_target ℂ p)
  · intro p j hj
    obtain ⟨i, c, he⟩ := hg p
    rw [Hol, contMDiffAt_iff_source, ModelWithCorners.Boundaryless.range_eq_univ,
      contMDiffWithinAt_univ]
    exact he.other h (mem_chart_target ℂ p) (by rwa [(chartAt ℂ p).left_inv (mem_chart_source _ _)])

def unitIndex (i : Bool) : Fin 3 := if i then 0 else 1

def vec (i : Bool) (p : Point U t w k) : Fin 3 → ℂ :=
  if i then ![1, t i p.x, p.z i] else ![t i p.x, 1, p.z i]

omit [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma unit_eq (p : Point U t w k) (i : Bool) : vec i p (unitIndex i) = 1 := by
  cases i <;> rfl

omit [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma base_eq (p : Point U t w k) (i : Bool) :
    vec i p (unitIndex (!i)) = t i p.x := by cases i <;> rfl

omit [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma root_eq (p : Point U t w k) (i : Bool) : vec i p 2 = p.z i := by cases i <;> rfl

omit [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma vec_ne (i : Bool) (p : Point U t w k) : vec i p ≠ 0 := by
  intro e
  have a := unit_eq p i
  rw [e] at a
  exact zero_ne_one a

def proj (i : Bool) (p : Point U t w k) := Projectivization.mk ℂ (vec i p) (vec_ne i p)

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma compatible (h : PairModel U t w k) {p : Point U t w k} {i j}
    (hi : p.x ∈ U i) (hj : p.x ∈ U j) : proj i p = proj j p := by
  by_cases e : j = i
  · rw [e]
  have b : j = !i := bool_other e
  subst j
  symm
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨t (!i) p.x, ?_⟩
  have mul : t (!i) p.x * t i p.x = 1 := by
    rw [h.flip i _ hi, inv_mul_cancel₀ ((h.overlap i _ hi).mp hj)]
  have eq := p.flip i hi hj
  funext n
  rw [Pi.smul_apply, smul_eq_mul]
  have cases' : n = unitIndex i ∨ n = unitIndex (!i) ∨ n = 2 := by
    cases i <;> fin_cases n <;> decide
  rcases cases' with rfl | rfl | rfl
  · have v : vec (!i) p (unitIndex i) = t (!i) p.x := by
      simpa only [Bool.not_not] using base_eq p (!i)
    rw [unit_eq, v, mul_one]
  · rw [base_eq, unit_eq, mul]
  · rw [root_eq, root_eq, eq]

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma embedding (h : PairModel U t w k) :
    ∃ e : Point U t w k → Projectivization ℂ (Fin 3 → ℂ), Function.Injective e ∧
      ∀ p i, p.x ∈ U i → e p = proj i p := by
  choose J hJ using h.cover
  let e := fun p : Point U t w k => proj (J p.x) p
  have rep (p : Point U t w k) (i) (hi : p.x ∈ U i) : e p = proj i p :=
    compatible h (hJ _) hi
  refine ⟨e, ?_, rep⟩
  intro p q eq
  let i := J p.x
  have hi : p.x ∈ U i := hJ _
  have hq : q.x ∈ U i := by
    by_cases a : J q.x = i
    · rw [← a]
      exact hJ _
    have b : i = !(J q.x) := bool_other (Ne.symm a)
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp
      (show proj i p = proj (J q.x) q from eq)
    have a' := congrFun hc (unitIndex i)
    rw [Pi.smul_apply, smul_eq_mul, unit_eq, b, base_eq] at a'
    rw [b]
    exact (h.overlap _ _ (hJ _)).mpr (fun z => zero_ne_one
      (a'.symm.trans (by rw [z, mul_zero])).symm)
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp
    ((rep p i hi).symm.trans (eq.trans (rep q i hq)))
  have a' := congrFun hc (unitIndex i)
  rw [Pi.smul_apply, smul_eq_mul, unit_eq, unit_eq, mul_one] at a'
  rw [a', one_smul] at hc
  have ez : p.z i = q.z i := by rw [← root_eq, ← root_eq q, hc]
  apply unique hi _ ez
  apply (h.side i).sep (p.x) hi (q.x) hq
  · rw [← base_eq p i, ← base_eq q i]
    exact (congrFun hc (unitIndex (!i))).symm
  · rw [← p.pow i hi, ← q.pow i hq, ez]

lemma immersion {A : Type} [TopologicalSpace A] [ChartedSpace ℂ A]
    [IsManifold 𝓘(ℂ, ℂ) ω A] {g : A → Fin 3 → ℂ} {p : A}
    (hg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω g p)
    (j : Fin 3) (he : ∀ q, g q j = chartAt ℂ p q) :
    mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) g p ≠ 0 := by
  let d := chartAt ℂ p
  let L : (Fin 3 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have eg : L ∘ g = (d : A → ℂ) := funext he
  have hd : Hol d p := (chart_parameter p).hol
  have hi : Hol d.symm (d p) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := p)).contMDiffAt
      (chart_target_mem_nhds ℂ p)
  have hl : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) ω L (g p) := L.contMDiffAt
  intro zero
  have dz : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) d p = 0 := by
    have t := mfderiv_comp p (hl.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
    rw [eg, zero, ContinuousLinearMap.comp_zero] at t
    exact t
  have inv : d.symm (d p) = p := d.left_inv (mem_chart_source ℂ p)
  have ider : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (d ∘ d.symm) (d p) =
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (id : ℂ → ℂ) (d p) :=
    (show d ∘ d.symm =ᶠ[𝓝 (d p)] id from
      d.eventually_right_inverse' (mem_chart_source ℂ p)).mfderiv_eq
  have hder := mfderiv_comp_of_eq (hd.mdifferentiableAt (by simp))
    (hi.mdifferentiableAt (by simp)) inv
  rw [ider, mfderiv_id, inv] at hder
  have h1 : (1 : ℂ) = (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) d p)
      ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) d.symm (d p)) (1 : ℂ)) := by
    have h := DFunLike.congr_fun hder (1 : ℂ)
    change (1 : ℂ) = (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) d p)
      ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) d.symm (d p)) (1 : ℂ)) at h
    exact h
  rw [dz] at h1
  exact (one_ne_zero : (1 : ℂ) ≠ 0) h1

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] in
lemma vec_hol [ChartedSpace ℂ (Point U t w k)] [IsManifold 𝓘(ℂ, ℂ) ω (Point U t w k)]
    (h : PairModel U t w k)
    (hg : ∀ p : Point U t w k, ∃ i c, Good (chartAt ℂ p) i c)
    (p : Point U t w k) {i} (hi : p.x ∈ U i) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ω (vec i) p := by
  obtain ⟨hx, hz⟩ := smooth h hg
  have base := ((h.side i).base _ hi).comp p (hx p)
  apply contMDiffAt_pi_space.mpr
  intro n
  have cases' : n = unitIndex i ∨ n = unitIndex (!i) ∨ n = 2 := by
    cases i <;> fin_cases n <;> decide
  rcases cases' with e | e | e
  · simp only [e, unit_eq]
    exact contMDiffAt_const
  · simp only [e, base_eq]
    exact base
  · simp only [e, root_eq]
    exact hz p i hi

end Point
end Cyclic

lemma realize (B : CompactComplexCurve.{0}) :
    letI := B.topology
    letI := B.charts
    ∀ (U : Bool → Set B.carrier) (t w : Bool → B.carrier → ℂ) (k : ℕ),
      PairModel U t w k → (∃ x y : B.carrier, x ≠ y) → Dominated B := by
  let := B.topology
  let := B.charts
  let := B.analytic
  let := B.compact
  let := B.hausdorff
  let := B.connected
  rintro U t w k h ⟨x, y, ne⟩
  let D := Point U t w k
  let : T2Space D := Point.hausdorff h
  let : CompactSpace D := Point.compact h
  let : ConnectedSpace D := Point.connected h
  obtain ⟨C, manifold, hg⟩ := Point.charts h
  let : ChartedSpace ℂ D := C
  let : IsManifold 𝓘(ℂ, ℂ) ω D := manifold
  let : SecondCountableTopology D := ChartedSpace.secondCountable_of_sigmaCompact ℂ D
  let curve : CompactComplexCurve.{0} :=
    { carrier := D
      topology := Point.topology
      hausdorff := Point.hausdorff h
      secondCountable := inferInstanceAs (SecondCountableTopology D)
      compact := Point.compact h
      connected := Point.connected h
      charts := C
      analytic := manifold }
  obtain ⟨e, inj, rep⟩ := Point.embedding h
  obtain ⟨p, hp⟩ := Point.onto h x
  obtain ⟨q, hq⟩ := Point.onto h y
  refine ⟨curve, ⟨e, inj, ?_⟩, Point.x, (Point.smooth h hg).1, p, q,
    fun eq => ne (hp.symm.trans (eq.trans hq))⟩
  intro z
  obtain ⟨i, c, hz⟩ := hg z
  have hi := hz.side _ (mem_chart_source ℂ z)
  have hol := Point.vec_hol h hg z hi
  refine ⟨Point.unitIndex i, Point.vec i, hol, ?_, ?_⟩
  · apply Point.immersion hol (if c then 2 else Point.unitIndex (!i))
    intro r
    rw [hz.toFun]
    cases c
    · exact Point.base_eq r i
    · exact Point.root_eq r i
  · filter_upwards [Point.cont.continuousAt (x := z) ((h.side i).op.mem_nhds hi)] with r hr
    exact ⟨Point.unit_eq r i, Point.vec_ne i r, rep r i hr⟩

end OMA.DoubleLine
end

open OMA.DoubleLine

theorem OMA.solution : OMA.R_mo_118224_R1.H3 := by
  intro B L
  let := B.topology
  let := B.charts
  let := B.analytic
  let := B.hausdorff
  let := B.compact
  let := B.connected
  let := L.topology
  let := L.charts
  let := L.analytic
  let := L.hausdorff
  let := L.compact
  rintro ⟨e, he, line⟩ ⟨f, hf, nc, hd⟩
  obtain ⟨ho, hs, hfin⟩ := H1_holds B L f hf nc
  by_cases hi : Function.Injective f
  · apply degree_one B L ⟨e, he⟩ f hf nc
    intro l
    exact (ncard_le_one (hfin l)).mpr fun x hx y hy =>
      hi ((show f x = l from hx).trans (show f y = l from hy).symm)
  obtain ⟨x, y, ne⟩ := nc
  let : Nontrivial L.carrier := ⟨⟨f x, f y, ne⟩⟩
  obtain ⟨a, b, hab⟩ := line_of_plane L e he line
  have h : Double f := ⟨hf, ho, hs, hfin, hd, hi⟩
  obtain ⟨d, s, model⟩ := local_model h hab
  obtain ⟨U, t, w, k, pair⟩ := model.toPair
  exact realize B U t w k pair ⟨x, y, fun eq => ne (congrArg f eq)⟩

