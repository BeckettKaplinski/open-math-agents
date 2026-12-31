import OMAStatements.S_mo_299811

-- Reduction mo-299811.R1
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_299811_R1

open scoped Manifold ContDiff Topology
open Set Filter OMA.S_mo_299811

/- The geometric inputs below are open. The analytic implications are proved here.

H1 asks for an initial contact level in dimension six. Its components may have
arbitrary fundamental groups. Only a thickening on the positive side needs to be
simply connected, with the same primitive extending over that thickening.
The negative side contains a parametrized torus of constant nonzero area.
The ambient class is represented modulo an exact form by a constant two-form
in local potentials G. Only their derivatives have to agree on overlaps.

One possible construction to investigate uses two copies of a truncated
Hilbert modular threefold joined by Liouville cylinders. For background see
Borisov and Gunnells (arXiv:1108.1820, section 3) and the construction of
Liouville pairs by Massot, Niederkrüger and Wendl (arXiv:1111.6008).
In the discriminant 49 field the unit -2 cos(2π/7) has signs (-,+,+).
For the cylinder with momenta
  (2 sinh(t) exp(-s), 2 cosh(t) exp(-r), 2 cosh(t) exp(s+r))
the Jacobian is 8 cosh(t) (1 + 3 sinh(t)^2), including at the middle.

A strategy for the cap is to resolve the interior elliptic points of the
full quotient, retaining the cusp. For the basis 1, w, w²-2 with w=2 cos(2π/7),
each T(a)S has a fixed point in the product of upper half planes, as does S.
Use these relations to bound the cusp translations, and then the diagonal
units, by disks. Blow up a smooth point and take a very ample hyperplane
of class dL-E. A line in E meets it once, useful for moving the disks off it.
Try a finite base change from an abelian threefold over projective three-space,
keeping the images of the cusp and these disks in an evenly covered ball.
The exceptional plane can lift an elliptic curve if its image plane contains
the image of that curve. Pull back an ample class from the abelian factor.
It is important to match the primitive from a single local frame over the ball
to the cusp primitive, so the disks have an exact neighborhood. Local lifts of
the two abelian maps, made constant at the seams, would give G.
-/
def H1 : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
    (_ : ConnectedSpace M) (_ : ChartedSpace (E 6) M) (_ : IsManifold 𝓘(ℝ, E 6) ∞ M)
    (A : LocalForms 6 M 2) (h : M → ℝ),
    Symplectic A ∧ ContMDiff 𝓘(ℝ, E 6) 𝓘(ℝ, ℝ) ∞ h ∧ (∃ x, h x = 0) ∧
    (∃ U : Set M, IsOpen U ∧ {x | h x = 0} ⊆ U ∧
      SimplyConnectedSpace {x // x ∈ U ∧ 0 ≤ h x} ∧
      ∃ B : LocalForms 6 M 1, PrimitiveOn A B U ∧ ∀ x, h x = 0 →
        let c := chartAt (E 6) x
        ∃ v, (∀ w, A x (c x) ![v,w] = B x (c x) ![w]) ∧
          0 < fderiv ℝ (fun y => h (c.symm y)) (c x) v) ∧
    (∃ (f : E 2 → M) (u v : E 2) (L : E 2 →L[ℝ] Alt 2 1),
      ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 6) ∞ f ∧ (∀ z, h (f z) < 0) ∧
      Function.Periodic f u ∧ Function.Periodic f v ∧ L u (fun _ => v) ≠ L v (fun _ => u) ∧
      ∀ z, let c := chartAt (E 6) (f z)
           extDeriv L z = (A (f z) (c (f z))).compContinuousLinearMap (fderiv ℝ (c ∘ f) z)) ∧
    ∃ (k : ℕ) (L : E k →L[ℝ] Alt k 1) (D : LocalForms 6 M 1) (G : M → E 6 → E k),
      FormOn D univ ∧ (∀ a, ContDiffOn ℝ ∞ (G a) (chartAt (E 6) a).target) ∧
      (∀ a b x, let c := chartAt (E 6) a
                let d := chartAt (E 6) b
                x ∈ c.source → x ∈ d.source →
                fderiv ℝ (G a) (c x) = (fderiv ℝ (G b) (d x)).comp
                  (fderiv ℝ (d ∘ c.symm) (c x))) ∧
      ∀ a y, y ∈ (chartAt (E 6) a).target →
        A a y = extDeriv (D a) y + (extDeriv L 0).compContinuousLinearMap (fderiv ℝ (G a) y)

/- H2 is a local enlargement problem. The envisaged route is subcritical
Weinstein handle attachment in the positive part of U. Isotropic generator
loops there have bounding disks of area zero by the common primitive.
The remaining geometric work includes making disjoint disks isotropic relative
to their collars and joining boundary components along a tree of arcs.
The inclusion in the conclusion preserves the original torus. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (E 6) M] [IsManifold 𝓘(ℝ, E 6) ∞ M]
    (A : LocalForms 6 M 2) (h : M → ℝ),
    Symplectic A → ContMDiff 𝓘(ℝ, E 6) 𝓘(ℝ, ℝ) ∞ h → (∃ x, h x = 0) →
    (∃ U : Set M, IsOpen U ∧ {x | h x = 0} ⊆ U ∧
      SimplyConnectedSpace {x // x ∈ U ∧ 0 ≤ h x} ∧
      ∃ B : LocalForms 6 M 1, PrimitiveOn A B U ∧ ∀ x, h x = 0 →
        let c := chartAt (E 6) x
        ∃ v, (∀ w, A x (c x) ![v,w] = B x (c x) ![w]) ∧
          0 < fderiv ℝ (fun y => h (c.symm y)) (c x) v) →
    ∃ g : M → ℝ, ContactCut A g ∧ {x | h x < 0} ⊆ {x | g x < 0}

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  {A : LocalForms n M 2}

variable [IsManifold 𝓘(ℝ, E n) ∞ M] {m k : ℕ} {f : E m → M} {V : Set M} {U : Set (E m)}

-- Pullback of chartwise primitives, including periodicity under translations.
lemma coord_smooth {x : E m} (hf : ContMDiffAt 𝓘(ℝ, E m) 𝓘(ℝ, E n) ∞ f x)
    {a : M} (ha : f x ∈ (chartAt (E n) a).source) :
    ContDiffAt ℝ ∞ (fun z => chartAt (E n) a (f z)) x := by
  exact ((contMDiffOn_chart.contMDiffAt ((chartAt (E n) a).open_source.mem_nhds ha)).comp x hf).contDiffAt

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
lemma form_smooth {B : LocalForms n M k} (hb : FormOn B V) (hv : IsOpen V)
    {a x : M} (hx : x ∈ V) (ha : x ∈ (chartAt (E n) a).source) :
    ContDiffAt ℝ ∞ (B a) (chartAt (E n) a x) := by
  let c := chartAt (E n) a
  have ht := c.map_source ha
  apply (hb.1 a).contDiffAt
  exact inter_mem (c.open_target.mem_nhds ht)
    ((c.continuousAt_symm ht).preimage_mem_nhds (hv.mem_nhds (by rwa [c.left_inv ha])))

lemma transition_deriv {x : E m} (hf : ContMDiffAt 𝓘(ℝ, E m) 𝓘(ℝ, E n) ∞ f x)
    {a b : M} (ha : f x ∈ (chartAt (E n) a).source) (hb : f x ∈ (chartAt (E n) b).source) :
    let c := chartAt (E n) a
    let d := chartAt (E n) b
    fderiv ℝ (fun z => d (f z)) x =
      (fderiv ℝ (fun y => d (c.symm y)) (c (f x))).comp (fderiv ℝ (fun z => c (f z)) x) := by
  let c := chartAt (E n) a
  let d := chartAt (E n) b
  have hi : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ c.symm (c (f x)) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source ha))
  have hd : ContDiffAt ℝ ∞ (fun y => d (c.symm y)) (c (f x)) :=
    coord_smooth hi (a := b) (by rw [c.left_inv ha]; exact hb)
  have he : (fun z => d (f z)) =ᶠ[𝓝 x] (fun y => d (c.symm y)) ∘ (fun z => c (f z)) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds ha)] with z hz
    simp only [Function.comp_apply, c.left_inv hz]
  exact he.fderiv_eq.trans (fderiv_comp x (hd.differentiableAt (by simp))
    ((coord_smooth hf ha).differentiableAt (by simp)))

lemma pb_eq {B : LocalForms n M k} (hb : FormOn B V) {x : E m} (hx : f x ∈ V)
    (hf : ContMDiffAt 𝓘(ℝ, E m) 𝓘(ℝ, E n) ∞ f x)
    {a : M} (ha : f x ∈ (chartAt (E n) a).source) :
    (B (f x) (chartAt (E n) (f x) (f x))).compContinuousLinearMap
      (fderiv ℝ (fun z => chartAt (E n) (f x) (f z)) x) =
      (B a (chartAt (E n) a (f x))).compContinuousLinearMap
      (fderiv ℝ (fun z => chartAt (E n) a (f z)) x) := by
  have hc := mem_chart_source (E n) (f x)
  rw [hb.2 (f x) a (f x) hx hc ha, transition_deriv hf hc ha]
  rfl

lemma pullback_one_smooth {g : E m → E n} {b : E n → Alt n 1} {x : E m}
    (hg : ContDiffAt ℝ ∞ g x) (hb : ContDiffAt ℝ ∞ b (g x)) :
    ContDiffAt ℝ ∞ (fun z => (b (g z)).compContinuousLinearMap (fderiv ℝ g z)) x := by
  let e (i : ℕ) := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E i) (F := ℝ) (0 : Fin 1)
  have h1 : ContDiffAt ℝ ∞ (fun z => (e n).symm (b (g z))) x :=
    (e n).symm.contDiff.contDiffAt.comp x (hb.comp x hg)
  have h2 := h1.clm_comp (hg.fderiv_right (m := ∞) (by simp))
  have h3 := (e m).contDiff.contDiffAt.comp x h2
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  ext v
  change b (g z) (fderiv ℝ g z ∘ v) = b (g z) (fun _ => fderiv ℝ g z (v 0))
  congr 1
  exact funext (fun i => by rw [Subsingleton.elim i 0]; rfl)

lemma pb_primitive {B : LocalForms n M 1} (hb : PrimitiveOn A B V) (hv : IsOpen V)
    (hu : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, E m) 𝓘(ℝ, E n) ∞ f U) (hmap : MapsTo f U V) :
    let P := fun x => (B (f x) (chartAt (E n) (f x) (f x))).compContinuousLinearMap
      (fderiv ℝ (fun z => chartAt (E n) (f x) (f z)) x)
    ContDiffOn ℝ ∞ P U ∧
    ∀ x ∈ U, ∀ a, f x ∈ (chartAt (E n) a).source →
      extDeriv P x = (A a (chartAt (E n) a (f x))).compContinuousLinearMap
        (fderiv ℝ (fun z => chartAt (E n) a (f z)) x) := by
  intro P
  have local_pull (x : E m) (hx : x ∈ U) (a : M) (ha : f x ∈ (chartAt (E n) a).source) :
      ContDiffAt ℝ ∞ P x ∧
      extDeriv P x = (A a (chartAt (E n) a (f x))).compContinuousLinearMap
        (fderiv ℝ (fun z => chartAt (E n) a (f z)) x) := by
    let g := fun z => chartAt (E n) a (f z)
    have hx' := hf.contMDiffAt (hu.mem_nhds hx)
    have hg : ContDiffAt ℝ ∞ g x := coord_smooth hx' ha
    have hb' : ContDiffAt ℝ ∞ (B a) (g x) := form_smooth hb.1 hv (hmap hx) ha
    have he : P =ᶠ[𝓝 x] (fun z => (B a (g z)).compContinuousLinearMap (fderiv ℝ g z)) := by
      filter_upwards [hu.mem_nhds hx, hx'.continuousAt.preimage_mem_nhds
        ((chartAt (E n) a).open_source.mem_nhds ha)] with z hz hza
      exact pb_eq hb.1 (hmap hz) (hf.contMDiffAt (hu.mem_nhds hz)) hza
    refine ⟨(pullback_one_smooth hg hb').congr_of_eventuallyEq he, ?_⟩
    rw [he.extDeriv_eq, extDeriv_pullback (hb'.differentiableAt (by simp)) hg
      (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))]
    exact congrArg (fun w : Alt n 2 => w.compContinuousLinearMap (fderiv ℝ g x))
      (hb.2 a (f x) (hmap hx) ha)
  exact ⟨fun x hx => (local_pull x hx (f x) (mem_chart_source _ _)).1.contDiffWithinAt,
    fun x hx a ha => (local_pull x hx a ha).2⟩

lemma pb_period {t : E m} (hf : ContMDiff 𝓘(ℝ, E m) 𝓘(ℝ, E n) ∞ f)
    (ht : Function.Periodic f t) (B : LocalForms n M k) :
    Function.Periodic (fun x => (B (f x) (chartAt (E n) (f x) (f x))).compContinuousLinearMap
      (fderiv ℝ (fun z => chartAt (E n) (f x) (f z)) x)) t := by
  intro z
  dsimp only
  rw [ht z]
  let g := fun x => chartAt (E n) (f z) (f x)
  have hg : DifferentiableAt ℝ g (z + t) :=
    (coord_smooth (hf (z+t)) (a := f z) (by rw [ht z]; exact mem_chart_source _ _)).differentiableAt (by simp)
  have he : g ∘ (fun x => x + t) = g := funext fun x => congrArg (chartAt (E n) (f z)) (ht x)
  have hd := hg.hasFDerivAt.comp z ((hasFDerivAt_id z (𝕜 := ℝ)).add_const t)
  change HasFDerivAt (g ∘ (fun x => x + t)) _ _ at hd
  rw [he] at hd
  have hd' : fderiv ℝ g z = fderiv ℝ g (z+t) := hd.fderiv
  exact congrArg (fun l => (B (f z) (chartAt (E n) (f z) (f z))).compContinuousLinearMap l) hd'.symm

/- A periodic primitive and a linear primitive of the same two-form differ
by a gradient on Euclidean space. Comparing the two orders of translation
forces the skew part of the linear primitive on the periods to vanish. -/
lemma one_curl {b : E m → Alt m 1} {z : E m} (hb : DifferentiableAt ℝ b z)
    (u v : E m) :
    let e := ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := E m) (F := ℝ) (0 : Fin 1)
    extDeriv b z ![u, v] = (fderiv ℝ (fun x => e.symm (b x)) z u) v -
      (fderiv ℝ (fun x => e.symm (b x)) z v) u := by
  intro e
  let w := fun x => e.symm (b x)
  have hw : DifferentiableAt ℝ w z := e.symm.differentiableAt.comp z hb
  rw [extDeriv_apply hb, Fin.sum_univ_two]
  have h0 : (fun x => b x ((0 : Fin 2).removeNth ![u, v])) = fun x => w x v := by
    funext x
    change b x _ = b x (fun _ => v)
    congr 1
    funext i
    fin_cases i
    rfl
  have h1 : (fun x => b x ((1 : Fin 2).removeNth ![u, v])) = fun x => w x u := by
    funext x
    change b x _ = b x (fun _ => u)
    congr 1
    funext i
    fin_cases i
    rfl
  have he (t : E m) : fderiv ℝ (fun x => w x t) z =
      (fderiv ℝ w z).flip t := by
    rw [fderiv_clm_apply hw (differentiableAt_const t)]
    simp
  rw [h0, h1, he, he]
  simp [sub_eq_add_neg, w]

lemma potential_diff {b c : E m → Alt m 1} (hb : Differentiable ℝ b)
    (hc : Differentiable ℝ c) (he : ∀ z, extDeriv b z = extDeriv c z) :
    let e := ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := E m) (F := ℝ) (0 : Fin 1)
    ∃ G : E m → ℝ, ∀ x, HasFDerivAt G (e.symm (b x) - e.symm (c x)) x := by
  intro e
  have h1 : Differentiable ℝ (fun x => e.symm (b x)) := e.symm.differentiable.comp hb
  have h2 : Differentiable ℝ (fun x => e.symm (c x)) := e.symm.differentiable.comp hc
  obtain ⟨G, hG⟩ := (convex_univ (𝕜 := ℝ) (E := E m)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    (𝕜 := ℝ) isOpen_univ (h1.sub h2).differentiableOn (by
      intro a _ x y
      have eq := congrArg (fun s : Alt m 2 => s ![x,y]) (he a)
      rw [one_curl (hb a), one_curl (hc a)] at eq
      rw [fderiv_sub (h1 a) (h2 a)]
      simp only [sub_apply]
      linarith)
  exact ⟨G, fun x => hG x (mem_univ _)⟩

lemma period_shift {D : E m → ℝ} {d : E m → E m →L[ℝ] ℝ}
    (hd : ∀ x, HasFDerivAt D (d x) x) (u : E m) (l : E m →L[ℝ] ℝ)
    (h : ∀ x, d (x + u) = d x + l) (x : E m) :
    D (x + u) - D x - l x = D u - D 0 := by
  let F := fun z => D (z + u) - D z - l z
  have hF (z : E m) : HasFDerivAt F (0 : E m →L[ℝ] ℝ) z := by
    have e : HasFDerivAt (fun x => D (x + u)) (d (z + u)) z :=
      (hd (z+u)).comp z ((hasFDerivAt_id z (𝕜 := ℝ)).add_const u)
    have hd' := (e.sub (hd z)).sub (l.hasFDerivAt (x := z))
    rw [h z, add_sub_cancel_left, sub_self] at hd'
    exact hd'
  simpa only [F, zero_add, map_zero, sub_zero] using
    is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun z => (hF z).differentiableAt) (fun z => (hF z).fderiv) x 0

lemma period_obstruction (b : E m →L[ℝ] Alt m 1) {c : E m → Alt m 1}
    (hc : Differentiable ℝ c) (he : ∀ z, extDeriv b z = extDeriv c z)
    {u v : E m} (hu : Function.Periodic c u) (hv : Function.Periodic c v) :
    b u (fun _ => v) = b v (fun _ => u) := by
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := E m) (F := ℝ) (0 : Fin 1)
  obtain ⟨D, hd⟩ := potential_diff b.differentiable hc he
  have h₁ := period_shift hd u (e.symm (b u)) (fun x => by
    rw [map_add, map_add, hu x]; abel) v
  have h₂ := period_shift hd v (e.symm (b v)) (fun x => by
    rw [map_add, map_add, hv x]; abel) u
  rw [add_comm v u] at h₁
  change e.symm (b u) v = e.symm (b v) u
  linarith

lemma nonexact_via_torus (hv : IsOpen V) (hf : ContMDiff 𝓘(ℝ, E m) 𝓘(ℝ, E n) ∞ f)
    (hmap : ∀ z, f z ∈ V) {u v : E m} (hu : Function.Periodic f u) (hv' : Function.Periodic f v)
    (b : E m →L[ℝ] Alt m 1)
    (he : ∀ z, let c := chartAt (E n) (f z)
               extDeriv b z = (A (f z) (c (f z))).compContinuousLinearMap (fderiv ℝ (c ∘ f) z))
    (hne : b u (fun _ => v) ≠ b v (fun _ => u)) :
    ¬ ∃ B : LocalForms n M 1, PrimitiveOn A B V := by
  rintro ⟨B, hB⟩
  obtain ⟨hp, hq⟩ := pb_primitive hB hv isOpen_univ hf.contMDiffOn (fun {x} _ => hmap x)
  have hh := (contDiffOn_univ.mp hp).differentiable (by simp)
  exact hne (period_obstruction b hh
    (fun z => (he z).trans (hq z (mem_univ _) (f z) (mem_chart_source _ _)).symm)
    (pb_period hf hu B) (pb_period hf hv' B))

/- Use four convex open sets in punctured three-space. Normalize each
potential against the first one. Triple intersections give agreement
at one point of every pairwise overlap and convexity propagates it. -/
lemma gradient_difference {s : Set (E 3)} (hs : IsOpen s) (hsc : Convex ℝ s)
    {p : E 3 → E 3 →L[ℝ] E k} {F G : E 3 → E k}
    (hf : ∀ z ∈ s, HasFDerivAt F (p z) z) (hg : ∀ z ∈ s, HasFDerivAt G (p z) z)
    {x y : E 3} (hx : x ∈ s) (hy : y ∈ s) :
    F x - G x = F y - G y := by
  have H (z) (hz : z ∈ s) : HasFDerivAt (F - G) (0 : E 3 →L[ℝ] E k) z := by
    simpa using (hf z hz).sub (hg z hz)
  exact hs.is_const_of_fderiv_eq_zero hsc.isPreconnected
    (fun z hz => (H z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (H z hz).fderiv) hx hy

lemma glue_gradients {U : Set (E 3)} (C : Fin 4 → Set (E 3)) (ho : ∀ i, IsOpen (C i))
    (hc : ∀ i, Convex ℝ (C i)) (hcover : ∀ x, x ∈ U ↔ ∃ i, x ∈ C i)
    (ht : ∀ i j, ∃ x, x ∈ C 0 ∧ x ∈ C i ∧ x ∈ C j)
    (p : E 3 → E 3 →L[ℝ] E k) (hp : DifferentiableOn ℝ p U)
    (hs : ∀ z ∈ U, ∀ u v, fderiv ℝ p z u v = fderiv ℝ p z v u) :
    ∃ F : E 3 → E k, ∀ z ∈ U, HasFDerivAt F (p z) z := by
  classical
  have hsub (i) : C i ⊆ U := fun z hz => (hcover z).mpr ⟨i, hz⟩
  have localF (i) := (hc i).exists_forall_hasFDerivAt_of_fderiv_symmetric (𝕜 := ℝ)
    (ho i) (hp.mono (hsub i)) (fun z hz => hs z (hsub i hz))
  choose F hf using localF
  have pick (i) : ∃ x, x ∈ C 0 ∧ x ∈ C i := by
    obtain ⟨x,hx,hi,-⟩ := ht i i
    exact ⟨x,hx,hi⟩
  choose a ha ha' using pick
  let G (i) := fun x => F i x - (F i (a i) - F 0 (a i))
  have hg (i) (x) (hx : x ∈ C i) : HasFDerivAt (G i) (p x) x :=
    (hf i x hx).sub_const _
  have align (i) (z) (hz : z ∈ C 0) (hi : z ∈ C i) : G i z = F 0 z := by
    have eq := gradient_difference (p := p) ((ho i).inter (ho 0)) ((hc i).inter (hc 0))
      (fun w hw => hf i w hw.1) (fun w hw => hf 0 w hw.2)
      (x := z) (y := a i) ⟨hi,hz⟩ ⟨ha' i,ha i⟩
    dsimp [G]
    rw [← eq]
    abel
  have agree (i j) (z) (hi : z ∈ C i) (hj : z ∈ C j) : G i z = G j z := by
    obtain ⟨y,hy,yi,yj⟩ := ht i j
    have eq := gradient_difference (p := p) ((ho i).inter (ho j)) ((hc i).inter (hc j))
      (fun w hw => hg i w hw.1) (fun w hw => hg j w hw.2)
      (x := z) (y := y) ⟨hi,hj⟩ ⟨yi,yj⟩
    rw [align i y hy yi, align j y hy yj, sub_self] at eq
    exact sub_eq_zero.mp eq
  let T (x) := if h : x ∈ U then G ((hcover x).mp h).choose x else 0
  refine ⟨T, fun z hz => ?_⟩
  obtain ⟨i, hi⟩ := (hcover z).mp hz
  refine (hg i z hi).congr_of_eventuallyEq ?_
  filter_upwards [(ho i).mem_nhds hi] with w hw
  dsimp only [T]
  rw [dif_pos (hsub i hw)]
  exact agree _ i w (((hcover w).mp (hsub i hw)).choose_spec) hw

lemma four_open_sets :
    ∃ C : Fin 4 → Set (E 3), (∀ i, IsOpen (C i)) ∧ (∀ i, Convex ℝ (C i)) ∧
    (∀ x, x ≠ 0 ↔ ∃ i, x ∈ C i) ∧ (∀ i j, ∃ x, x ∈ C 0 ∧ x ∈ C i ∧ x ∈ C j) := by
  let p : Fin 3 → E 3 →L[ℝ] ℝ := EuclideanSpace.proj
  let L : Fin 4 → E 3 →L[ℝ] ℝ := ![p 0,p 1,p 2,-(p 0+p 1+p 2)]
  let C := fun i => {x | 0 < L i x}
  refine ⟨C, fun i => isOpen_lt continuous_const (L i).continuous,
    fun i => convex_halfSpace_gt (L i).isLinear 0, ?_, ?_⟩
  · intro x
    constructor
    · contrapose!
      intro h
      have h0 : x 0 ≤ 0 := le_of_not_gt (h 0)
      have h1 : x 1 ≤ 0 := le_of_not_gt (h 1)
      have h2 : x 2 ≤ 0 := le_of_not_gt (h 2)
      have h3 : -(x 0 + x 1 + x 2) ≤ 0 := le_of_not_gt (h 3)
      ext i
      change x i = 0
      fin_cases i <;> simp <;> linarith
    · rintro ⟨i, hi⟩ rfl
      exact (lt_irrefl (0 : ℝ)) (by simpa only [C, mem_ofPred_eq, map_zero] using hi)
  · let a : Fin 4 → E 3 :=
      ![WithLp.toLp 2 ![-3,1,1],WithLp.toLp 2 ![1,-3,1],WithLp.toLp 2 ![1,1,-3],
         WithLp.toLp 2 ![1,1,1]]
    have ha (i j : Fin 4) (h : i ≠ j) : a i ∈ C j := by
      fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | change (0:ℝ) < 1; norm_num |
        change (0:ℝ) < -(_ + _ + _); norm_num [p, a, EuclideanSpace.proj];
          first | change (1:ℝ) < 2; norm_num | change (2:ℝ) < -(-3); norm_num
    have aux : ∀ i j : Fin 4, ∃ t : Fin 4, t ≠ 0 ∧ t ≠ i ∧ t ≠ j := by decide
    intro i j
    obtain ⟨t, ht, hi, hj⟩ := aux i j
    exact ⟨a t, ha _ _ ht, ha _ _ hi, ha _ _ hj⟩

lemma potential_punctured (p : E 3 → E 3 →L[ℝ] E k)
    (hp : ∀ x, x ≠ 0 → ∃ g : E 3 → E k, ContDiffAt ℝ ∞ g x ∧
      p =ᶠ[𝓝 x] fderiv ℝ g) :
    ∃ F : E 3 → E k, ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z ∧ fderiv ℝ F z = p z := by
  obtain ⟨C, ho, hc, hcover, ht⟩ := four_open_sets
  have hd : DifferentiableOn ℝ p {x | x ≠ 0} := by
    intro x hx
    obtain ⟨g, hg, he⟩ := hp x hx
    exact (((hg.fderiv_right (m := ∞) (by simp)).congr_of_eventuallyEq he).differentiableAt
      (by simp)).differentiableWithinAt
  have hs (z) (hz : z ≠ 0) (u v) : fderiv ℝ p z u v = fderiv ℝ p z v u := by
    obtain ⟨g, hg, he⟩ := hp z hz
    rw [he.fderiv_eq]
    exact (hg.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).eq u v
  obtain ⟨F,hF⟩ := glue_gradients (U := {x | x ≠ 0}) C ho hc hcover ht p hd hs
  refine ⟨F,fun z hz => ⟨?_,(hF z hz).fderiv⟩⟩
  obtain ⟨g, hg, he⟩ := hp z hz
  have hnear : ∀ᶠ y in 𝓝 z, y ≠ 0 ∧ HasFDerivAt g (p y) y := by
    have h1 : ContDiffAt ℝ 1 g z := hg.of_le (by simp)
    filter_upwards [he, h1.eventually (by simp), isOpen_ne.mem_nhds hz] with y hy hgy hne
    exact ⟨hne, by rw [hy]; exact (hgy.differentiableAt (by simp)).hasFDerivAt⟩
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hnear
  apply (hg.add (contDiffAt_const (c := F z - g z))).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds z hr] with y hy
  have e := gradient_difference (p := p) Metric.isOpen_ball (convex_ball z r)
    (fun w hw => hF w (hr' hw).1) (fun w hw => (hr' hw).2) hy (Metric.mem_ball_self hr)
  change F y = g y + (F z - g z)
  rw [← e]
  abel

-- Pull back the differentials of G and integrate them on the punctured domain.
lemma develop_map (G : M → E n → E k)
    (hs : ∀ a, ContDiffOn ℝ ∞ (G a) (chartAt (E n) a).target)
    (ht : ∀ a b x, let c := chartAt (E n) a
                   let d := chartAt (E n) b
                   x ∈ c.source → x ∈ d.source →
                   fderiv ℝ (G a) (c x) = (fderiv ℝ (G b) (d x)).comp
                     (fderiv ℝ (d ∘ c.symm) (c x)))
    {g : E 3 → M} (hg : ContMDiffOn 𝓘(ℝ, E 3) 𝓘(ℝ, E n) ∞ g {x | x ≠ 0}) :
    ∃ F : E 3 → E k, ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z ∧
      ∀ a, g z ∈ (chartAt (E n) a).source →
        fderiv ℝ F z = (fderiv ℝ (G a) (chartAt (E n) a (g z))).comp
          (fderiv ℝ (fun y => chartAt (E n) a (g y)) z) := by
  let q (a : M) (z : E 3) := (fderiv ℝ (G a) (chartAt (E n) a (g z))).comp
    (fderiv ℝ (fun y => chartAt (E n) a (g y)) z)
  let p (z : E 3) := q (g z) z
  have hh (z) (hz : z ≠ 0) := hg.contMDiffAt (isOpen_ne.mem_nhds hz)
  have he (z) (hz : z ≠ 0) (a) (ha : g z ∈ (chartAt (E n) a).source) :
      p z = q a z := by
    have h0 := mem_chart_source (E n) (g z)
    unfold p q
    rw [ht _ _ _ h0 ha, transition_deriv (hh z hz) h0 ha]
    rfl
  have hp (x : E 3) (hx : x ≠ 0) : ∃ F : E 3 → E k, ContDiffAt ℝ ∞ F x ∧
      p =ᶠ[𝓝 x] fderiv ℝ F := by
    let c := chartAt (E n) (g x)
    have hs' (z) (hz : g z ∈ c.source) : ContDiffAt ℝ ∞ (G (g x)) (c (g z)) :=
      (hs (g x)).contDiffAt (c.open_target.mem_nhds (c.map_source hz))
    have ha : g x ∈ c.source := mem_chart_source _ _
    refine ⟨G (g x) ∘ (fun z => c (g z)), (hs' x ha).comp x (coord_smooth (hh x hx) ha), ?_⟩
    filter_upwards [isOpen_ne.mem_nhds hx, (hh x hx).continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds ha)] with z hz hza
    exact (he z hz (g x) hza).trans (fderiv_comp z ((hs' z hza).differentiableAt (by simp))
      ((coord_smooth (hh z hz) hza).differentiableAt (by simp))).symm
  obtain ⟨F, hF⟩ := potential_punctured p hp
  exact ⟨F, fun z hz => ⟨(hF z hz).1, fun a ha => (hF z hz).2.trans (he z hz a ha)⟩⟩

-- Add the exact part to the primitive obtained from the global potential.
lemma class_spherical (L : E k →L[ℝ] Alt k 1) (D : LocalForms n M 1) (G : M → E n → E k)
    (hd : FormOn D univ)
    (hs : ∀ a, ContDiffOn ℝ ∞ (G a) (chartAt (E n) a).target)
    (ht : ∀ a b x, let c := chartAt (E n) a
                   let d := chartAt (E n) b
                   x ∈ c.source → x ∈ d.source →
                   fderiv ℝ (G a) (c x) = (fderiv ℝ (G b) (d x)).comp
                     (fderiv ℝ (d ∘ c.symm) (c x)))
    (ha : ∀ a y, y ∈ (chartAt (E n) a).target →
        A a y = extDeriv (D a) y + (extDeriv L 0).compContinuousLinearMap (fderiv ℝ (G a) y)) :
    SphericallyTrivial A := by
  intro f hf
  let U := {x : E 3 | x ≠ 0}
  have hu : IsOpen U := isOpen_ne
  obtain ⟨F, hF⟩ := develop_map G hs ht hf
  have hD : PrimitiveOn (fun a => extDeriv (D a)) D univ := ⟨hd, fun _ _ _ _ => rfl⟩
  obtain ⟨hP, hdP⟩ := pb_primitive hD isOpen_univ hu hf (fun {_} _ => trivial)
  let P := fun x => (D (f x) (chartAt (E n) (f x) (f x))).compContinuousLinearMap
      (fderiv ℝ (fun z => chartAt (E n) (f x) (f z)) x)
  let Q := fun z => (L (F z)).compContinuousLinearMap (fderiv ℝ F z)
  have hQ (z : E 3) (hz : z ≠ 0) : ContDiffAt ℝ ∞ Q z :=
    pullback_one_smooth (hF z hz).1 L.contDiff.contDiffAt
  refine ⟨P + Q, hP.add (fun z hz => (hQ z hz).contDiffWithinAt), ?_⟩
  intro z hz a hx
  have hdiff : DifferentiableAt ℝ P z :=
    (hP.contDiffAt (hu.mem_nhds hz)).differentiableAt (by simp)
  have hQ' : extDeriv Q z = (extDeriv L 0).compContinuousLinearMap (fderiv ℝ F z) := by
    unfold Q
    rw [extDeriv_pullback L.differentiableAt (hF z hz).1
      (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))]
    simp only [extDeriv, L.fderiv]
  rw [extDeriv_add hdiff ((hQ z hz).differentiableAt (by simp)), hdP z hz a hx,
    hQ', (hF z hz).2 a hx, ha a _ ((chartAt (E n) a).map_source hx)]
  rfl

theorem main : H1 → H2 → type_of% @OMA.S_mo_299811.main := by
  rintro ⟨M,topM,t2M,compM,connM,charts,man,A,h,sym,sh,zh,collar,
    ⟨f,u,v,T,hf,hneg,hu,hv,hskew,ht⟩,k,L,D,G,hd,hs,htrans,he⟩ surgery
  obtain ⟨g,hg,hin⟩ := surgery M A h sym sh zh collar
  refine ⟨3, by decide, M,topM,t2M,compM,connM,charts,man,A,g,sym,
    class_spherical L D G hd hs htrans he,hg,?_⟩
  have hv' : IsOpen {x | g x < 0} := isOpen_lt hg.1.continuous continuous_const
  exact nonexact_via_torus (A := A) hv' hf (fun z => hin (hneg z)) hu hv T ht hskew

end OMA.R_mo_299811_R1

