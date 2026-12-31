import OMAReductions.R_arxiv_2606_06000_R3
import Mathlib

/-!
# Groups with small invariant neighbourhoods are precompact or ambitable

Let G be a Hausdorff topological group in which every neighbourhood of the identity contains one that is
invariant under conjugation. Every abelian topological group is of this kind. Then G is precompact or
ambitable. This is a case of a question of J. Pachl (Ambitable topological groups, Topology Appl. 156 (2009),
2200-2208, Question 1); see also his note Another ambitable group, arXiv 2606.06000 (2026).

What was known. Pachl proved that a topological group is precompact or ambitable in many cases, among them
all locally aleph_n-bounded groups for each natural number n, all locally compact groups, normed spaces, and
groups whose continuous pseudometrics lie under ones with density of uncountable cofinality. The case treated
in `Maxi` below, where a covering number is attained, is his method. The case where no covering number is
attained is done here for groups with small invariant neighbourhoods. Other groups are not touched.

The proof. Fix a bi-invariant pseudometric and count, at each radius, the centres whose balls contain a right
translate of every finite set. Two radii with the same count are chosen. A finite list of small shifts is fixed
for each finite pattern before the points are known; one of the shifts always moves the points away from all
earlier centres. Repeating this at smaller and smaller scales places all patterns in the group so that one
uniformly continuous function follows them all.

CREDIT
Proof and Lean text by GPT-6.3 Astra; question chosen, plan, outline and assembly by Claude Opus 5.6.
-/

section
namespace Amb
open Cardinal Topology

variable {G : Type} [Group G]

/-- A real pseudometric invariant under left and right multiplication. -/
structure Bi (ρ : G → G → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ ρ x y
  self : ∀ x, ρ x x = 0
  symm : ∀ x y, ρ x y = ρ y x
  tri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z
  left : ∀ a x y, ρ (a * x) (a * y) = ρ x y
  right : ∀ a x y, ρ (x * a) (y * a) = ρ x y

/-- The closed `r`-balls around `P` cover the group. -/
def Cov (ρ : G → G → ℝ) (r : ℝ) (P : Set G) : Prop := ∀ x, ∃ p ∈ P, ρ x p ≤ r

/-- They contain a right translate of every finite set. -/
def Thick (ρ : G → G → ℝ) (r : ℝ) (P : Set G) : Prop :=
  ∀ F : Finset G, ∃ b : G, ∀ x ∈ F, ∃ p ∈ P, ρ (x * b) p ≤ r

/-- The least number of closed `r`-balls that cover the group. -/
noncomputable def cov (ρ : G → G → ℝ) (r : ℝ) : Cardinal.{0} :=
  sInf {κ | ∃ P : Set G, #P = κ ∧ Cov ρ r P}

noncomputable def thk (ρ : G → G → ℝ) (r : ℝ) : Cardinal.{0} :=
  sInf {κ | ∃ P : Set G, #P = κ ∧ Thick ρ r P}

def NoFinite (ρ : G → G → ℝ) : Prop := ∀ P : Set G, P.Finite → ¬ Cov ρ (1 / 4) P

def HasMax (ρ : G → G → ℝ) : Prop := ∃ s : ℝ, 0 < s ∧ ∀ r : ℝ, 0 < r → cov ρ r ≤ cov ρ s

/-- Bounded by one and 2-Lipschitz. -/
def Lip (ρ : G → G → ℝ) (f : G → ℝ) : Prop :=
  (∀ x, |f x| ≤ 1) ∧ ∀ x y, |f x - f y| ≤ 2 * ρ x y

/-- Bounded, uniformly continuous, with every `Lip` function approximated by right translates. -/
def Good (ρ : G → G → ℝ) (h : G → ℝ) : Prop :=
  (∀ x, |h x| ≤ 1) ∧ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y, ρ x y < δ → |h x - h y| < ε) ∧
    ∀ f : G → ℝ, Lip ρ f → ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ a : G, ∀ x ∈ F, |h (x * a) - f x| < ε

/-- An admissible labelled tuple. -/
def Adm (ρ : G → G → ℝ) {m : ℕ} (z : Fin m → G) (v : Fin m → ℝ) : Prop :=
  (∀ i, |v i| ≤ 1) ∧ ∀ i j, |v i - v j| ≤ 2 * ρ (z i) (z j)

/-- Lemma 10, for one pair `u`, `E`. -/
def Level (ρ : G → G → ℝ) (u E : ℝ) : Prop :=
  ∃ g : ℝ, 0 < g ∧ g < u ∧ ∃ A : ∀ m : ℕ, (Fin m → G) → (Fin m → ℝ) → Prop,
    (∀ m z v, A m z v → Adm ρ z v) ∧
    (∀ m (z : Fin m → G) (v : Fin m → ℝ), Adm ρ z v →
      ∃ a : G, ρ a 1 ≤ 2 * u ∧ A m (fun i => z i * a) v) ∧
    ∀ m w v m' w' v', A m w v → A m' w' v' → ∀ i j, ρ (w i) (w' j) < g → |v i - v' j| ≤ E

/-- Lemmas 8 and 9 together: localization and avoidance at one radius `u`. -/
def Avoid (ρ : G → G → ℝ) (u : ℝ) : Prop :=
  ∃ (r R : ℝ) (lam : Cardinal.{0}), 0 < r ∧ r < R ∧ R < u ∧ ℵ₀ ≤ lam ∧
    (∃ H : Set G, #H ≤ lam ∧ ∀ F : Finset G, ∃ b : G, ρ b 1 ≤ u ∧ ∀ x ∈ F, ∃ p ∈ H, ρ (x * b) p ≤ r) ∧
    ∀ P : Set G, #P < lam → ∀ m : ℕ, 0 < m → ∃ S : Finset G, S.Nonempty ∧ (∀ s ∈ S, ρ s 1 ≤ u) ∧
      ∀ y : Fin m → G, ∃ s ∈ S, ∀ i, ∀ p ∈ P, R < ρ (y i * s) p

/-- Lemmas 4 and 6. -/
def MaxLaw : Prop := ∀ (G : Type) [Group G] (ρ : G → G → ℝ), Bi ρ → NoFinite ρ → HasMax ρ →
  ∃ h : G → ℝ, Good ρ h

/-- Lemmas 6 to 9. -/
def AvoidLaw : Prop := ∀ (G : Type) [Group G] (ρ : G → G → ℝ), Bi ρ → NoFinite ρ → ¬ HasMax ρ →
  ∀ u : ℝ, 0 < u → u ≤ 1 / 4 → Avoid ρ u

/-- Lemma 10. -/
def LevelLaw : Prop := ∀ (G : Type) [Group G] (ρ : G → G → ℝ), Bi ρ →
  ∀ u E : ℝ, 0 < u → u ≤ E / 64 → Avoid ρ u → Level ρ u E

/-- Lemmas 3, 11 and 12. -/
def GlueLaw : Prop := ∀ (G : Type) [Group G] (ρ : G → G → ℝ), Bi ρ → (∀ x y, ρ x y ≤ 1) →
  (∀ u E : ℝ, 0 < u → u ≤ 1 / 4 → u ≤ E / 64 → Level ρ u E) → ∃ h : G → ℝ, Good ρ h

theorem goodLaw (hM : MaxLaw) (hA : AvoidLaw) (hL : LevelLaw) (hG : GlueLaw)
    (G : Type) [Group G] (ρ : G → G → ℝ) (hρ : Bi ρ) (h1 : ∀ x y, ρ x y ≤ 1) (hn : NoFinite ρ) :
    ∃ h : G → ℝ, Good ρ h := by
  by_cases hm : HasMax ρ
  · exact hM G ρ hρ hn hm
  · exact hG G ρ hρ h1 fun u E h0 h4 hE => hL G ρ hρ u E h0 hE (hA G ρ hρ hn hm u h0 h4)

end Amb
end

section
namespace Amb.Site

open Filter Set Topology OMA.S_arxiv_2606_06000 OMA.R_arxiv_2606_06000_R3
open scoped Uniformity SetRel

variable {X : Type}

/-- A single entourage survives passage to a coarser, metrizable uniformity. -/
private theorem thin [orig : UniformSpace X] {W : SetRel X X} (hW : W ∈ 𝓤 X) :
    ∃ u : UniformSpace X, 𝓤[orig] ≤ 𝓤[u] ∧ W ∈ 𝓤[u] ∧ (𝓤[u]).IsCountablyGenerated := by
  let S := {s : SetRel X X // s ∈ 𝓤 X ∧ s.IsSymm}
  obtain ⟨s, hs, hsym, hsW⟩ := symm_of_uniformity hW
  have step (t : S) : ∃ v : S, v.val ○ v.val ⊆ t.val := by
    obtain ⟨v, hv, hv', hvt⟩ := comp_symm_mem_uniformity_sets t.property.1
    exact ⟨⟨v, hv, hv'⟩, hvt⟩
  let U : ℕ → S := Nat.rec ⟨s, hs, hsym⟩ fun _ t => (step t).choose
  have hcomp (n : ℕ) : (U (n+1)).val ○ (U (n+1)).val ⊆ (U n).val :=
    (step (U n)).choose_spec
  let L := ⨅ n, 𝓟 (U n).val
  have hB : L.HasAntitoneBasis (fun n => (U n).val) :=
    HasAntitoneBasis.iInf_principal (antitone_nat_of_succ_le fun n =>
      (subset_comp_self_of_mem_uniformity (U (n+1)).property.1).trans (hcomp n))
  have hL : 𝓤 X ≤ L := le_iInf fun n => le_principal_iff.mpr (U n).property.1
  have hsymm : ∀ r ∈ L, Prod.swap ⁻¹' r ∈ L := by
    intro r hr
    obtain ⟨n, hn⟩ := hB.mem_iff.mp hr
    exact hB.mem_iff.mpr ⟨n, fun ⟨_, _⟩ h => hn ((U n).property.2.symm _ _ h)⟩
  have hsq : ∀ r ∈ L, ∃ t ∈ L, t ○ t ⊆ r := by
    intro r hr
    obtain ⟨n, hn⟩ := hB.mem_iff.mp hr
    exact ⟨_, hB.mem (n+1), (hcomp n).trans hn⟩
  let u := UniformSpace.ofCore (UniformSpace.Core.mk' L
    (fun _ hr _ => refl_mem_uniformity (hL hr)) hsymm hsq)
  exact ⟨u, hL, hB.mem_iff.mpr ⟨0, hsW⟩, hB.toHasBasis.isCountablyGenerated⟩

private structure Gauge (d : X → X → ℝ) : Prop where
  pos : ∀ x y, 0 ≤ d x y
  diag : ∀ x, d x x = 0
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

private theorem separate [UniformSpace X] {W : SetRel X X} (hW : W ∈ 𝓤 X) :
    ∃ d : X → X → ℝ, Gauge d ∧ (∀ x y, d x y < 1 → (x,y) ∈ W) ∧
      ∀ ε : ℝ, 0 < ε → {p : X × X | d p.1 p.2 < ε} ∈ 𝓤 X := by
  obtain ⟨u, hu, hw, hc⟩ := thin hW
  obtain ⟨m, rfl⟩ := @UniformSpace.metrizable_uniformity X u hc
  let : PseudoMetricSpace X := m
  obtain ⟨r, hr, hsub⟩ := Metric.mem_uniformity_dist.mp hw
  refine ⟨fun x y => dist x y / r, ⟨fun _ _ => div_nonneg dist_nonneg hr.le,
    fun x => by rw [dist_self, zero_div], fun x y => by rw [dist_comm x y], ?_⟩, ?_, ?_⟩
  · intro x y z
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle x y z) hr.le
  · intro x y h
    exact hsub ((div_lt_one hr).mp h)
  · intro ε hε
    apply hu
    apply Metric.mem_uniformity_dist.mpr
    exact ⟨ε * r, mul_pos hε hr, fun _ _ h => (div_lt_iff₀ hr).mpr h⟩

variable {G : Type} [Group G]

private theorem truncate {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ≤ b + c) :
    min 1 a ≤ min 1 b + min 1 c := by
  rcases le_total 1 b with h₁ | h₁
  · rw [min_eq_left h₁]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one hc))
  rcases le_total 1 c with h₂ | h₂
  · rw [min_eq_left h₂]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min zero_le_one hb))
  rw [min_eq_right h₁, min_eq_right h₂]
  exact (min_le_right _ _).trans h

/-- Take all two-sided translates to enforce both invariances. -/
private theorem invariant (q : G → G → ℝ) (hq : Gauge q) (hb : ∀ x y, q x y ≤ 1) :
    ∃ ρ : G → G → ℝ, Bi ρ ∧ (∀ x y, ρ x y ≤ 1) ∧ (∀ x y, q x y ≤ ρ x y) ∧
      ∀ x y (r : ℝ), (∀ a b, q (a*x*b) (a*y*b) ≤ r) → ρ x y ≤ r := by
  let T (x y : G) (p : G × G) := q (p.1*x*p.2) (p.1*y*p.2)
  let ρ (x y : G) := ⨆ p, T x y p
  have lower (x y a b : G) : q (a*x*b) (a*y*b) ≤ ρ x y := by
    have h : BddAbove (range (T x y)) := ⟨1, by
      rintro _ ⟨p, rfl⟩
      exact hb _ _⟩
    exact le_ciSup h (a,b)
  have upper (x y : G) (r : ℝ) (h : ∀ a b, q (a*x*b) (a*y*b) ≤ r) : ρ x y ≤ r :=
    ciSup_le fun p => h p.1 p.2
  have dom (x y : G) : q x y ≤ ρ x y := by
    simpa only [one_mul, mul_one] using lower x y 1 1
  have nn (x y : G) := (hq.pos x y).trans (dom x y)
  have flip (x y : G) : ρ x y ≤ ρ y x :=
    upper x y _ fun a b => (hq.sym _ _).trans_le (lower y x a b)
  have left (c x y : G) : ρ (c*x) (c*y) ≤ ρ x y := by
    apply upper
    intro a b
    rw [← mul_assoc a c x, ← mul_assoc a c y]
    exact lower x y (a*c) b
  have right (c x y : G) : ρ (x*c) (y*c) ≤ ρ x y := by
    apply upper
    intro a b
    simpa only [mul_assoc] using lower x y a (c*b)
  refine ⟨ρ, ⟨nn, ?_, fun x y => le_antisymm (flip x y) (flip y x), ?_, ?_, ?_⟩,
    fun x y => upper x y 1 fun _ _ => hb _ _, dom, upper⟩
  · exact fun x => le_antisymm (upper x x 0 fun _ _ => (hq.diag _).le) (nn x x)
  · exact fun x y z => upper x z _ fun a b =>
      (hq.tri _ (a*y*b) _).trans (add_le_add (lower x y a b) (lower y z a b))
  · intro c x y
    apply le_antisymm (left c x y)
    simpa only [inv_mul_cancel_left] using left c⁻¹ (c*x) (c*y)
  · intro c x y
    apply le_antisymm (right c x y)
    simpa only [mul_inv_cancel_right] using right c⁻¹ (x*c) (y*c)

variable [TopologicalSpace G] [IsTopologicalGroup G]

private theorem distance (hs : ∀ U ∈ nhds (1 : G), ∃ V ∈ nhds (1 : G), V ⊆ U ∧ ∀ g : G, ∀ v ∈ V, g * v * g⁻¹ ∈ V)
    (hn : ¬ @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) univ)
    (D : RightPseudometric G) :
    ∃ ρ : G → G → ℝ, Bi ρ ∧ (∀ x y, ρ x y ≤ 1) ∧ NoFinite ρ ∧
      (∀ x y, min 1 (D.dist x y) ≤ ρ x y) ∧
      ∀ ε : ℝ, 0 < ε → {x | ρ x 1 < ε} ∈ 𝓝 (1 : G) := by
  let := IsTopologicalGroup.rightUniformSpace G
  unfold TotallyBounded at hn
  obtain ⟨W, hw⟩ := not_forall.mp hn
  obtain ⟨hW, hbad⟩ := Classical.not_imp.mp hw
  obtain ⟨d, hd, hsep, hsmall⟩ := separate hW
  let q (x y : G) := min 1 (D.dist x y + d x y)
  have hpos (x y : G) := add_nonneg (D.nonneg x y) (hd.pos x y)
  have hq : Gauge q := by
    refine ⟨fun x y => le_min zero_le_one (hpos x y), ?_, ?_, ?_⟩
    · intro x
      simp only [q, D.self, hd.diag, add_zero, min_eq_right zero_le_one]
    · intro x y
      unfold q
      rw [D.symm x y, hd.sym x y]
    · intro x y z
      apply truncate (hpos x y) (hpos y z)
      rw [add_add_add_comm]
      exact add_le_add (D.triangle x y z) (hd.tri x y z)
  obtain ⟨ρ, hρ, h1, hdom, hup⟩ := invariant q hq (fun _ _ => min_le_left _ _)
  refine ⟨ρ, hρ, h1, ?_, ?_, ?_⟩
  · intro P hP hcov
    apply hbad
    refine ⟨P, hP, ?_⟩
    intro x _
    obtain ⟨p, hp, hxp⟩ := hcov x
    refine mem_iUnion₂.mpr ⟨p, hp, hsep x p ?_⟩
    have hlt : min 1 (D.dist x p + d x p) < 1 :=
      ((hdom x p).trans hxp).trans_lt (by norm_num)
    exact (le_add_of_nonneg_left (D.nonneg x p)).trans_lt
      ((min_lt_iff.mp hlt).resolve_left (lt_irrefl _))
  · exact fun x y =>
      (min_le_min le_rfl (le_add_of_nonneg_right (hd.pos x y))).trans (hdom x y)
  · intro ε hε
    have hhalf := half_pos hε
    have hD : Continuous (fun x : G => D.dist x 1) :=
      D.continuous_dist.comp (continuous_id.prodMk continuous_const)
    have hU : {x | D.dist x 1 < ε/2/2} ∈ 𝓝 (1 : G) :=
      hD.continuousAt.preimage_mem_nhds (Iio_mem_nhds
        ((D.self 1).trans_lt (half_pos hhalf)))
    obtain ⟨U, hu, hsub⟩ := mem_comap.mp (show
        {p : G × G | d p.1 p.2 < ε/2/2} ∈
          comap (fun p : G × G => p.2 * p.1⁻¹) (𝓝 1) from hsmall _ (half_pos hhalf))
    obtain ⟨V, hv, hVU, hconj⟩ := hs _ (inter_mem hu hU)
    refine mem_of_superset hv fun x hx => lt_of_le_of_lt (hup x 1 (ε/2) ?_) (half_lt_self hε)
    intro a b
    have hmem : a*x*b * (a*1*b)⁻¹ ∈ U ∩ {z | D.dist z 1 < ε/2/2} := by
      rw [mul_one, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
      exact hVU (hconj a x hx)
    have hd' : d (a*1*b) (a*x*b) < ε/2/2 := @hsub (a*1*b, a*x*b) hmem.1
    have hD' : D.dist (a*x*b) (a*1*b) < ε/2/2 := by
      rw [← D.rightInvariant _ _ (a*1*b)⁻¹, mul_inv_cancel]
      exact hmem.2
    refine (min_le_right _ _).trans ?_
    rw [hd.sym (a*x*b) (a*1*b)]
    exact (add_lt_add hD' hd').le.trans_eq (add_halves _)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem orbit {h f : G → ℝ}
    (ha : ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ a : G, ∀ x ∈ F, |h (x*a) - f x| < ε) :
    f ∈ closure (range fun a : G => fun x : G => h (x*a)) := by
  apply mem_closure_iff_nhds.mpr
  intro s hs
  rw [nhds_pi] at hs
  obtain ⟨F, t, ht, hts⟩ := Filter.mem_pi'.mp hs
  have hV : (⋂ x ∈ F, (fun z : ℝ => z + f x) ⁻¹' t x) ∈ 𝓝 (0 : ℝ) := by
    apply (biInter_finset_mem F).mpr
    intro x _
    have hc : Continuous (fun z : ℝ => z + f x) := continuous_id.add continuous_const
    exact hc.continuousAt.preimage_mem_nhds (by rw [zero_add]; exact ht x)
  obtain ⟨ε, he, hsub⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨a, ha'⟩ := ha F ε he
  refine ⟨_, hts ?_, a, rfl⟩
  intro x hx
  have hball : h (x*a) - f x ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact ha' x hx
  have hmem : h (x*a) - f x + f x ∈ t x := mem_iInter₂.mp (hsub hball) x hx
  rwa [sub_add_cancel] at hmem

theorem siteLaw (hG : ∀ (G : Type) [Group G] (ρ : G → G → ℝ), Bi ρ →
    (∀ x y, ρ x y ≤ 1) → NoFinite ρ → ∃ h : G → ℝ, Good ρ h) :
    OMA.R_arxiv_2606_06000_R3.H1 := by
  intro G _ _ _ _ hs
  apply or_iff_not_imp_left.mpr
  intro hn D
  obtain ⟨ρ, hρ, h1, hnf, hdom, hsmall⟩ := distance hs hn D
  obtain ⟨h, hb, hu, ha⟩ := hG G ρ hρ h1 hnf
  refine ⟨h, ⟨1, hb⟩, ?_, ?_⟩
  · let := IsTopologicalGroup.rightUniformSpace G
    apply uniformContinuous_def.mpr
    intro s hs'
    obtain ⟨ε, he, hsub⟩ := Metric.mem_uniformity_dist.mp hs'
    obtain ⟨δ, hd, hδ⟩ := hu ε he
    rw [uniformity_eq_comap_nhds_one']
    refine mem_comap.mpr ⟨_, hsmall δ hd, ?_⟩
    rintro ⟨x,y⟩ (hxy : ρ (y*x⁻¹) 1 < δ)
    apply hsub
    rw [Real.dist_eq]
    apply hδ
    rw [hρ.symm, ← hρ.right x⁻¹, mul_inv_cancel]
    exact hxy
  · rintro f ⟨hf, hD⟩
    apply orbit
    apply ha f
    refine ⟨hf, fun x y => ?_⟩
    rw [two_mul]
    rcases le_total 1 (D.dist x y) with hle | hle
    · have hge := hdom x y
      rw [min_eq_left hle] at hge
      exact (abs_sub _ _).trans (add_le_add ((hf x).trans hge) ((hf y).trans hge))
    · have hge := hdom x y
      rw [min_eq_right hle] at hge
      exact ((hD x y).trans hge).trans (le_add_of_nonneg_right (hρ.nonneg x y))

end Amb.Site
end

section
namespace Amb.Maxi
open Cardinal

variable {G : Type} [Group G] {ρ : G → G → ℝ} {s : ℝ}

private theorem attained (d : Bi ρ) {r : ℝ} (hr : 0 < r) :
    ∃ P : Set G, #P = cov ρ r ∧ Cov ρ r P := by
  let S := {κ | ∃ P : Set G, #P = κ ∧ Cov ρ r P}
  have h : S.Nonempty :=
    ⟨#(Set.univ : Set G), Set.univ, rfl, fun x => ⟨x, Set.mem_univ x, (d.self x).trans_le hr.le⟩⟩
  exact csInf_mem h

omit [Group G] in
private theorem bound {r : ℝ} {P : Set G} (h : Cov ρ r P) : cov ρ r ≤ #P :=
  csInf_le (OrderBot.bddBelow _) ⟨P, rfl, h⟩

private theorem radius (d : Bi ρ) (hn : NoFinite ρ) (hm : HasMax ρ) :
    ∃ s, 0 < s ∧ ℵ₀ ≤ cov ρ s ∧ ∀ r, 0 < r → cov ρ r ≤ cov ρ s := by
  obtain ⟨t, ht, hm⟩ := hm
  let s := min t (1 / 4)
  have hs : 0 < s := lt_min ht (by norm_num)
  obtain ⟨P, hp, hc⟩ := attained d hs
  have h : ∀ u, s ≤ u → Cov ρ u P := by
    intro u hu x
    obtain ⟨p, hP, hx⟩ := hc x
    exact ⟨p, hP, hx.trans hu⟩
  refine ⟨s, hs, ?_, fun r hr => (hm r hr).trans ((bound (h t (min_le_left ..))).trans_eq hp)⟩
  rw [← hp]
  exact le_of_not_gt fun hf => hn P (lt_aleph0_iff_set_finite.mp hf) (h _ (min_le_right ..))

private theorem centers (d : Bi ρ) (hi : ℵ₀ ≤ cov ρ s)
    (hm : ∀ r, 0 < r → cov ρ r ≤ cov ρ s) :
    ∃ H : Set G, #H ≤ cov ρ s ∧ ∀ δ : ℝ, 0 < δ → ∀ x, ∃ p : H, ρ x p < δ := by
  have hp (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) :=
    div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  choose P he hc using fun n => attained d (hp n)
  refine ⟨⋃ n, P n, (mk_iUnion_le P).trans (Cardinal.mul_le_of_le hi
    (mk_le_aleph0.trans hi) (ciSup_le' fun n => (he n).trans_le (hm _ (hp n)))), ?_⟩
  intro δ hδ x
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨p, hP, hx⟩ := hc n x
  exact ⟨⟨p, Set.mem_iUnion.mpr ⟨n, hP⟩⟩, hx.trans_lt hn⟩

private theorem smallUnion {ι α : Type} {κ : Cardinal} (hi : ℵ₀ ≤ κ) (ht : #ι < κ)
    (P : ι → Set α) (hp : ∀ i, (P i).Finite) : #(⋃ i, P i) < κ := by
  rcases finite_or_infinite ι with hf | hf
  · exact (Set.finite_iUnion hp).lt_aleph0.trans_le hi
  refine (mk_iUnion_le P).trans_lt (lt_of_le_of_lt ?_ ht)
  exact Cardinal.mul_le_of_le (aleph0_le_mk ι) le_rfl
    (ciSup_le' fun i => (hp i).lt_aleph0.le.trans (aleph0_le_mk ι))

-- Each earlier record rules out a finite family of balls for the new shift.
private theorem separate {ι α : Type} (d : Bi ρ) (hi : ℵ₀ ≤ cov ρ s) (ht : #ι ≤ cov ρ s)
    (T : ι → Finset α) (p : α → G) :
    ∃ a : ι → G, ∀ i j, i ≠ j → ∀ x ∈ T i, ∀ y ∈ T j, s < ρ (p x * a i) (p y * a j) := by
  classical
  obtain ⟨ordI, wfI, hI⟩ := exists_ord_eq_type_lt ι
  have step (i : ι) (b : ∀ j, j < i → G) :
      ∃ a : G, ∀ j, ∀ l : j < i, ∀ x ∈ T i, ∀ y ∈ T j, s < ρ (p x * a) (p y * b j l) := by
    let P (j : Set.Iio i) := Set.range fun z : T i × T j.val =>
      (p z.1.val)⁻¹ * (p z.2.val * b j.val j.property)
    have hP := smallUnion hi ((mk_Iio_lt i hI).trans_le ht) P
      (fun _ => Set.finite_range _)
    by_contra! h
    apply hP.not_ge
    apply bound
    intro a
    obtain ⟨j, l, x, hx, y, hy, hxy⟩ := h a
    refine ⟨(p x)⁻¹ * (p y * b j l), Set.mem_iUnion.mpr
      ⟨⟨j, l⟩, ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩⟩, ?_⟩
    rw [← d.left (p x), mul_inv_cancel_left]
    exact hxy
  let nextShift (i : ι) (b : ∀ j, j < i → G) := (step i b).choose
  let a : ι → G := wellFounded_lt.fix nextShift
  have later (i j : ι) (l : j < i) (x) (hx : x ∈ T i) (y) (hy : y ∈ T j) :
      s < ρ (p x * a i) (p y * a j) := by
    have eq : a i = nextShift i (fun k _ => a k) := wellFounded_lt.fix_eq _ _
    rw [eq]
    exact (step i (fun k _ => a k)).choose_spec j l x hx y hy
  refine ⟨a, ?_⟩
  intro i j hij x hx y hy
  rcases lt_or_gt_of_ne hij with l | l
  · rw [d.symm]
    exact later j i l y hy x hx
  exact later i j l x hx y hy

private theorem recordBound {H : Type} {κ : Cardinal} (hi : ℵ₀ ≤ κ) (hh : #H ≤ κ) :
    #(Finset (H × ℚ)) ≤ κ := by
  rcases finite_or_infinite (H × ℚ) with h | h
  · letI := Fintype.ofFinite (H × ℚ)
    exact mk_lt_aleph0.le.trans hi
  rw [mk_finset_of_infinite, mk_prod, lift_id, lift_id, Cardinal.mkRat]
  exact Cardinal.mul_le_of_le hi hh hi

-- The supremum is the least K-Lipschitz majorant of the labels above the floor.
private theorem envelope {ι : Type} (d : Bi ρ) {K : ℝ} (hk : 0 < K)
    (z : ι → G) (v : ι → ℝ) (hv : ∀ i, v i ≤ 1) :
    ∃ h : G → ℝ, (∀ x, |h x| ≤ 1) ∧ (∀ x y, |h x - h y| ≤ K * ρ x y) ∧
      (∀ i, v i ≤ h (z i)) ∧
      ∀ x u, -1 ≤ u → (∀ i, v i - K * ρ x (z i) ≤ u) → h x ≤ u := by
  let S (x : G) : Set ℝ := insert (-1) (Set.range fun i => v i - K * ρ x (z i))
  let h (x : G) := sSup (S x)
  have upper (x : G) (u : ℝ) (hu : -1 ≤ u) (hc : ∀ i, v i - K * ρ x (z i) ≤ u) :
      u ∈ upperBounds (S x) := by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact hu
    exact hc i
  have one (x : G) : (1 : ℝ) ∈ upperBounds (S x) :=
    upper x 1 (by norm_num) fun i =>
      (sub_le_self _ (mul_nonneg hk.le (d.nonneg _ _))).trans (hv i)
  have floorH (x : G) : -1 ≤ h x := le_csSup ⟨1, one x⟩ (Set.mem_insert ..)
  have cone (x : G) (i : ι) : v i - K * ρ x (z i) ≤ h x :=
    le_csSup ⟨1, one x⟩ (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  have least (x : G) (u : ℝ) (hu : u ∈ upperBounds (S x)) : h x ≤ u :=
    csSup_le (Set.insert_nonempty ..) hu
  have diff (x y : G) : h x ≤ h y + K * ρ x y := by
    apply least
    apply upper
    · exact (floorH y).trans (le_add_of_nonneg_right (mul_nonneg hk.le (d.nonneg _ _)))
    intro i
    have ht := mul_le_mul_of_nonneg_left (d.tri y x (z i)) hk.le
    rw [d.symm y x] at ht
    linarith only [ht, cone y i]
  refine ⟨h, fun x => abs_le.mpr ⟨floorH x, least x 1 (one x)⟩, ?_, ?_,
    fun x u hu hc => least x u (upper x u hu hc)⟩
  · intro x y
    have hy := diff y x
    rw [d.symm y x] at hy
    exact abs_le.mpr ⟨by linarith only [hy], by linarith only [diff x y]⟩
  intro i
  have hc := cone (z i) i
  rwa [d.self, mul_zero, sub_zero] at hc

-- A record can be used by any target function lying above its rational samples.
private theorem encode {H : Type} (p : H → G) (d : Bi ρ) (hi : ℵ₀ ≤ cov ρ s)
    (hh : #H ≤ cov ρ s) {K : ℝ} (hk : 2 ≤ K) (hs : 2 ≤ K * s) :
    ∃ (h : G → ℝ) (a : Finset (H × ℚ) → G), (∀ x, |h x| ≤ 1) ∧
      (∀ x y, |h x - h y| ≤ K * ρ x y) ∧
      ∀ (R : Finset (H × ℚ)) (f : G → ℝ), Lip ρ f →
        (∀ w ∈ R, (w.2 : ℝ) ≤ f (p w.1)) →
        ∀ w ∈ R, (w.2 : ℝ) ≤ h (p w.1 * a R) ∧ h (p w.1 * a R) ≤ f (p w.1) := by
  have hk0 : 0 < K := lt_of_lt_of_le (by norm_num) hk
  obtain ⟨a, ha⟩ := separate d hi (recordBound hi hh) id (fun w : H × ℚ => p w.1)
  let I := Σ R : Finset (H × ℚ), ↥R
  let z (i : I) := p i.2.val.1 * a i.1
  let v (i : I) : ℝ := min (i.2.val.2 : ℝ) 1
  obtain ⟨h, hb, hl, lo, up⟩ := envelope d hk0 z v (fun _ => min_le_right ..)
  refine ⟨h, a, hb, hl, ?_⟩
  intro R f hf hr w hw
  have fw := abs_le.mp (hf.1 (p w.1))
  constructor
  · have hlow := lo ⟨R, ⟨w, hw⟩⟩
    change min (w.2 : ℝ) 1 ≤ h (p w.1 * a R) at hlow
    rwa [min_eq_left ((hr w hw).trans fw.2)] at hlow
  apply up _ _ fw.1
  rintro ⟨T, u, hu⟩
  change min (u.2 : ℝ) 1 - K * ρ (p w.1 * a R) (p u.1 * a T) ≤ f (p w.1)
  by_cases he : R = T
  · subst T
    rw [d.right]
    have hd := (abs_le.mp (hf.2 (p w.1) (p u.1))).1
    have hmul := mul_le_mul_of_nonneg_right hk (d.nonneg (p w.1) (p u.1))
    linarith only [hd, hmul, hr u hu, min_le_left (u.2 : ℝ) 1]
  have hfar : 2 ≤ K * ρ (p w.1 * a R) (p u.1 * a T) :=
    hs.trans (mul_le_mul_of_nonneg_left (ha R T he w hw u hu).le hk0.le)
  linarith only [hfar, fw.1, min_le_right (u.2 : ℝ) 1]

theorem maxLaw : MaxLaw := by
  classical
  intro G inst ρ d hn hm
  obtain ⟨s, hs, hi, hmax⟩ := radius d hn hm
  obtain ⟨H, hh, hd⟩ := centers d hi hmax
  let K := max 2 (2 / s)
  have hk : 2 ≤ K := le_max_left ..
  have hk0 : 0 < K := lt_of_lt_of_le (by norm_num) hk
  have hks : 2 ≤ K * s := (div_le_iff₀ hs).mp (le_max_right ..)
  obtain ⟨h, a, hb, hl, ha⟩ := encode (fun p : H => p.val) d hi hh hk hks
  refine ⟨h, hb, ?_, ?_⟩
  · intro ε he
    refine ⟨ε / K, div_pos he hk0, fun x y hxy => (hl x y).trans_lt ?_⟩
    rw [mul_comm]
    exact (lt_div_iff₀ hk0).mp hxy
  intro f hf F ε he
  have hk3 : 0 < K + 3 := by linarith only [hk0]
  let δ := ε / (K + 3)
  have hδ : 0 < δ := div_pos he hk3
  have heq : δ * (K + 3) = ε := div_mul_cancel₀ ε hk3.ne'
  choose p hp using hd δ hδ
  choose q hq hq' using fun x => exists_rat_btwn (sub_lt_self (f (p x)) hδ)
  let R := F.image fun x => (p x, q x)
  have hr : ∀ w ∈ R, (w.2 : ℝ) ≤ f (w.1.val) := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
    exact (hq' x).le
  refine ⟨a R, ?_⟩
  intro x hx
  have hw : (p x, q x) ∈ R := Finset.mem_image_of_mem _ hx
  have hval : (q x : ℝ) ≤ h ((p x).val * a R) ∧ h ((p x).val * a R) ≤ f (p x) :=
    ha R f hf hr _ hw
  have h1 := hl (x * a R) ((p x).val * a R)
  rw [d.right] at h1
  have h2 := abs_le.mp (hf.2 x (p x))
  have h3 := mul_lt_mul_of_pos_left (hp x) hk0
  apply abs_lt.mpr
  constructor
  · linarith only [heq, h3, hp x, (abs_le.mp h1).1, hval.1, hq x, h2.2]
  · linarith only [heq, h3, hp x, hδ, (abs_le.mp h1).2, hval.2, h2.1]

end Amb.Maxi
end

section
namespace Amb.Avoi

open Cardinal

variable {G : Type} [Group G] {ρ : G → G → ℝ} {u r R : ℝ}

private theorem cov_min (h : Bi ρ) (hr : 0 < r) :
    ∃ P : Set G, #P = cov ρ r ∧ Cov ρ r P := by
  unfold cov
  apply csInf_mem (s := {κ | ∃ P : Set G, #P = κ ∧ Cov ρ r P})
  exact ⟨_, Set.univ, rfl, fun x => ⟨x, Set.mem_univ _, (h.self x).le.trans hr.le⟩⟩

private theorem thk_min (h : Bi ρ) (hr : 0 < r) :
    ∃ P : Set G, #P = thk ρ r ∧ Thick ρ r P := by
  unfold thk
  apply csInf_mem (s := {κ | ∃ P : Set G, #P = κ ∧ Thick ρ r P})
  exact ⟨_, Set.univ, rfl, fun _ => ⟨1, fun x _ =>
    ⟨x * 1, Set.mem_univ _, (h.self _).le.trans hr.le⟩⟩⟩

omit [Group G] in
private theorem cov_bound {P : Set G} (hc : Cov ρ r P) : cov ρ r ≤ #P :=
  csInf_le (OrderBot.bddBelow _) ⟨P, rfl, hc⟩

private theorem thk_bound {P : Set G} (ht : Thick ρ r P) : thk ρ r ≤ #P :=
  csInf_le (OrderBot.bddBelow _) ⟨P, rfl, ht⟩

private theorem thk_anti (h : Bi ρ) (hr : 0 < r) (hle : r ≤ R) :
    thk ρ R ≤ thk ρ r := by
  obtain ⟨P, hP, ht⟩ := thk_min h hr
  rw [← hP]
  apply thk_bound
  intro F
  obtain ⟨b, hb⟩ := ht F
  refine ⟨b, fun x hx => ?_⟩
  obtain ⟨p, hp, hd⟩ := hb x hx
  exact ⟨p, hp, hd.trans hle⟩

private theorem cov_double (h : Bi ρ) (hr : 0 < r) :
    cov ρ (r + r) ≤ thk ρ r * thk ρ r := by
  classical
  obtain ⟨P, hP, ht⟩ := thk_min h hr
  let f : P × P → G := fun z => z.1.val * z.2.val⁻¹
  rw [← hP]
  refine (cov_bound (P := Set.range f) ?_).trans (mk_range_le (f := f))
  intro x
  obtain ⟨b, hb⟩ := ht {1, x}
  obtain ⟨p, hp, hd⟩ := hb 1 (Finset.mem_insert_self _ _)
  obtain ⟨q, hq, he⟩ := hb x (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [one_mul] at hd
  refine ⟨q * p⁻¹, ⟨(⟨q, hq⟩, ⟨p, hp⟩), rfl⟩, ?_⟩
  rw [← h.right p x (q * p⁻¹), inv_mul_cancel_right]
  refine (h.tri _ (x * b) _).trans (add_le_add ?_ he)
  rw [h.left, h.symm]
  exact hd

private theorem radii (h : Bi ρ) (hn : NoFinite ρ) (hm : ¬ HasMax ρ)
    (hu : 0 < u) (hu' : u ≤ 1 / 4) :
    ∃ r R : ℝ, 0 < r ∧ r < R ∧ R < u ∧ ℵ₀ ≤ thk ρ r ∧
      cov ρ u < thk ρ r ∧ thk ρ r = thk ρ R := by
  obtain ⟨C, hC, hc⟩ := cov_min h hu
  have hi : ℵ₀ ≤ cov ρ u := by
    rw [← hC]
    apply le_of_not_gt
    intro hf
    apply hn C (lt_aleph0_iff_set_finite.mp hf)
    intro x
    obtain ⟨c, hmem, hd⟩ := hc x
    exact ⟨c, hmem, hd.trans hu'⟩
  have hvex : ∃ v : ℝ, 0 < v ∧ cov ρ u < cov ρ v := by
    by_contra hno
    exact hm ⟨u, hu, fun v hv => le_of_not_gt fun hg => hno ⟨v, hv, hg⟩⟩
  obtain ⟨v, hv, hg⟩ := hvex
  have hvu : v < u := by
    apply lt_of_not_ge
    intro huv
    apply hg.not_ge
    rw [← hC]
    apply cov_bound
    intro x
    obtain ⟨c, hmem, hd⟩ := hc x
    exact ⟨c, hmem, hd.trans huv⟩
  have hw := half_pos hv
  have hwg : cov ρ u < thk ρ (v / 2) := by
    apply lt_of_not_ge
    intro hle
    have hh := cov_double h hw
    rw [add_halves] at hh
    exact hg.not_ge (hh.trans (mul_le_of_le hi hle hle))
  let L : Set Cardinal.{0} := {κ | ∃ s : ℝ, 0 < s ∧ s < v / 2 ∧ thk ρ s = κ}
  obtain ⟨a, ha, hav⟩ := exists_between hw
  have hl := isLeast_csInf (s := L) ⟨_, a, ha, hav, rfl⟩
  obtain ⟨r, hr, hrv, he⟩ := hl.1
  obtain ⟨R, hrR, hRv⟩ := exists_between hrv
  have hgr := hwg.trans_le (thk_anti h hr hrv.le)
  refine ⟨r, R, hr, hrR, hRv.trans ((half_lt_self hv).trans hvu), hi.trans hgr.le,
    hgr, le_antisymm ?_ (thk_anti h hr hrR.le)⟩
  exact he.le.trans (hl.2 ⟨R, hr.trans hrR, hRv, rfl⟩)

-- A finite set covered by at most k left translates of A.
private def covered (A : G → Prop) (k : ℕ) (K : Finset G) : Prop :=
  ∃ T : Finset G, T.card ≤ k ∧ ∀ z ∈ K, ∃ t ∈ T, A (t * z)

private theorem finite_translates (A : G → Prop) (k : ℕ)
    (hc : ∀ K : Finset G, covered A k K) :
    ∃ S : Finset G, ∀ F : Finset G, ∃ t : G, ∀ x ∈ F, ∃ s ∈ S, A (t * (x⁻¹ * s)) := by
  classical
  induction k with
  | zero =>
    obtain ⟨T, ht, hcov⟩ := hc {1}
    obtain ⟨t, hmem, _⟩ := hcov 1 (Finset.mem_singleton_self _)
    exact False.elim ((Finset.card_pos.mpr ⟨t, hmem⟩).not_ge ht)
  | succ k ih =>
    by_cases hsmall : ∀ K : Finset G, covered A k K
    · exact ih hsmall
    obtain ⟨S, hS⟩ := not_forall.mp hsmall
    refine ⟨S, fun F => ?_⟩
    let f : G × G → G := fun z => z.1⁻¹ * z.2
    let K := (F ×ˢ S).image f
    obtain ⟨T, ht, hcov⟩ := hc (insert 1 K)
    obtain ⟨t, hmem, _⟩ := hcov 1 (Finset.mem_insert_self _ _)
    refine ⟨t, fun x hx => ?_⟩
    by_contra hmiss
    apply hS
    refine ⟨(T.erase t).image (fun a => a * x⁻¹), Finset.card_image_le.trans
      (Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem hmem).trans_le ht)), ?_⟩
    intro s hs
    have hz : x⁻¹ * s ∈ K :=
      Finset.mem_image_of_mem f (Finset.mem_product.mpr ⟨hx, hs⟩ : (x, s) ∈ F ×ˢ S)
    obtain ⟨a, ha, hA⟩ := hcov _ (Finset.mem_insert_of_mem hz)
    have hne : a ≠ t := by
      rintro rfl
      exact hmiss ⟨s, hs, hA⟩
    exact ⟨a * x⁻¹, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, ha⟩),
      by rwa [mul_assoc]⟩

private theorem localize (h : Bi ρ) {C H : Set G} (hc : Cov ρ u C) (ht : Thick ρ r H)
    {lam : Cardinal.{0}} (hi : ℵ₀ ≤ lam) (hC : #C < lam) (hH : #H = lam) :
    ∃ D : Set G, #D ≤ lam ∧ ∀ F : Finset G, ∃ b : G, ρ b 1 ≤ u ∧
      ∀ x ∈ F, ∃ p ∈ D, ρ (x * b) p ≤ r := by
  let f : H × C → G := fun z => z.1.val * z.2.val⁻¹
  refine ⟨Set.range f, mk_range_le.trans (Cardinal.mul_le_of_le hi hH.le hC.le), ?_⟩
  intro F
  obtain ⟨a, ha⟩ := ht F
  obtain ⟨c, hmem, hd⟩ := hc a
  refine ⟨a * c⁻¹, ?_, fun x hx => ?_⟩
  · rw [← h.right c (a * c⁻¹) 1, inv_mul_cancel_right, one_mul]
    exact hd
  · obtain ⟨p, hp, he⟩ := ha x hx
    refine ⟨p * c⁻¹, ⟨(⟨p, hp⟩, ⟨c, hmem⟩), rfl⟩, ?_⟩
    rwa [← mul_assoc, h.right]

-- Covering every finite subset of the small ball would give a cover on all
-- finite subsets of G after multiplying the centers on the right by C.
private theorem escape (h : Bi ρ) {C P : Set G} (hc : Cov ρ u C)
    (hi : ℵ₀ ≤ thk ρ R) (hC : #C < thk ρ R) (hP : #P < thk ρ R) (m : ℕ) :
    ∃ S : Finset G, (∀ s ∈ S, ρ s 1 ≤ u) ∧
      ¬ covered (fun z => ∃ p ∈ P, ρ z p ≤ R) m S := by
  classical
  by_contra hall
  let A : G → Prop := fun z => ∃ p ∈ P, ∃ c ∈ C, ρ z (p * c) ≤ R
  have hglobal : ∀ K : Finset G, covered A m K := by
    intro K
    choose c hmem hd using hc
    let f : G → G := fun z => z * (c z)⁻¹
    have hball : ∀ s ∈ K.image f, ρ s 1 ≤ u := by
      intro s hs
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hs
      dsimp only [f]
      rw [← h.right (c z) _ 1, inv_mul_cancel_right, one_mul]
      exact hd z
    have hlocal : covered (fun z => ∃ p ∈ P, ρ z p ≤ R) m (K.image f) :=
      Classical.byContradiction fun hno => hall ⟨_, hball, hno⟩
    obtain ⟨T, ht, hcov⟩ := hlocal
    refine ⟨T, ht, fun z hz => ?_⟩
    obtain ⟨t, hT, p, hp, he⟩ := hcov _ (Finset.mem_image_of_mem f hz)
    refine ⟨t, hT, p, hp, c z, hmem z, ?_⟩
    dsimp only [f] at he
    rw [← mul_assoc] at he
    rwa [← h.right (c z)⁻¹ (t * z) (p * c z), mul_inv_cancel_right]
  obtain ⟨S, hs⟩ := finite_translates A m hglobal
  let g : S × P × C → G := fun z => z.1.val * (z.2.1.val * z.2.2.val)⁻¹
  have hsize : #(Set.range g) < thk ρ R :=
    mk_range_le.trans_lt (Cardinal.mul_lt_of_lt hi
      ((lt_aleph0_of_finite S).trans_le hi) (Cardinal.mul_lt_of_lt hi hP hC))
  apply hsize.not_ge
  apply thk_bound
  intro F
  obtain ⟨t, ht⟩ := hs F
  refine ⟨t⁻¹, fun x hx => ?_⟩
  obtain ⟨s, hS, p, hp, c, hc', he⟩ := ht x hx
  refine ⟨s * (p * c)⁻¹, ⟨(⟨s, hS⟩, ⟨p, hp⟩, ⟨c, hc'⟩), rfl⟩, ?_⟩
  rw [← h.right (p * c) (x * t⁻¹) (s * (p * c)⁻¹), inv_mul_cancel_right, h.symm]
  rw [← h.left (x * t⁻¹) (t * (x⁻¹ * s)) (p * c), ← mul_assoc (x * t⁻¹) t,
    inv_mul_cancel_right, mul_inv_cancel_left] at he
  exact he

theorem avoidLaw : AvoidLaw := by
  classical
  intro G inst ρ h hn hm u hu hu'
  obtain ⟨r, R, hr, hrR, hRu, hi, hlt, he⟩ := radii h hn hm hu hu'
  obtain ⟨C, hC, hc⟩ := cov_min h hu
  obtain ⟨H, hH, ht⟩ := thk_min h hr
  have hsmall := hC.trans_lt hlt
  refine ⟨r, R, thk ρ r, hr, hrR, hRu, hi, localize h hc ht hi hsmall hH, ?_⟩
  intro P hP m _
  rw [he] at hi hsmall hP
  obtain ⟨S, hball, hno⟩ := escape h hc hi hsmall hP m
  refine ⟨S, ?_, hball, fun y => ?_⟩
  · by_contra hempty
    exact hno ⟨∅, Nat.zero_le _, fun s hs => False.elim (hempty ⟨s, hs⟩)⟩
  · by_contra hbad
    apply hno
    refine ⟨Finset.univ.image y, Finset.card_image_le.trans ?_, fun s hs => ?_⟩
    · rw [Finset.card_univ, Fintype.card_fin]
    · by_contra hmiss
      apply hbad
      refine ⟨s, hs, fun i p hp => lt_of_not_ge fun hd => ?_⟩
      exact hmiss ⟨y i, Finset.mem_image_of_mem y (Finset.mem_univ i), p, hp, hd⟩

end Amb.Avoi
end

section
namespace Amb.Levl

open Cardinal

variable {G : Type} {lam : Cardinal.{0}}

private abbrev Entry (H : Set G) := Σ m : ℕ, (Fin m → H) × (Fin m → ℚ)

private theorem entry_le {H : Set G} (hl : ℵ₀ ≤ lam) (hh : #H ≤ lam) :
    #(Entry H) ≤ lam := by
  have bound (α : Type) (h : #α ≤ lam) (m : ℕ) : #(Fin m → α) ≤ lam := by
    rw [mk_arrow, lift_id, lift_id]
    exact (power_le_power_right h).trans (Cardinal.pow_le hl mk_lt_aleph0)
  unfold Entry
  rw [mk_sigma]
  refine (sum_le_sum _ (fun _ => lam) ?_).trans ?_
  · intro m
    rw [mk_prod, lift_id, lift_id]
    exact mul_le_of_le hl (bound H hh m) (bound ℚ (mkRat.le.trans hl) m)
  · rw [sum_const', mk_nat]
    exact mul_le_of_le hl hl le_rfl

private theorem union_lt {ι : Type} (hl : ℵ₀ ≤ lam) (hi : #ι < lam)
    (f : ι → Set G) (hf : ∀ i, (f i).Finite) : #(⋃ i, f i) < lam := by
  rcases lt_or_ge #ι ℵ₀ with h | h
  · let := lt_aleph0_iff_finite.mp h
    exact (Set.finite_iUnion hf).lt_aleph0.trans_le hl
  refine lt_of_le_of_lt (mk_iUnion_le_sum_mk.trans ?_) hi
  refine (sum_le_sum _ (fun _ => #ι) (fun i => (hf i).lt_aleph0.le.trans h)).trans ?_
  rw [sum_const', mul_eq_self h]

-- The recursion uses only finiteness of the earlier contributions.
private theorem selectLists {α : Type} (hl : ℵ₀ ≤ lam) (ha : #α ≤ lam)
    (sites : α → Finset G → Set G) (hf : ∀ x s, (sites x s).Finite)
    (test : α → Set G → Finset G → Prop)
    (step : ∀ x (P : Set G), #P < lam → ∃ s, test x P s) :
    ∃ (S : α → Finset G) (P : α → Set G), (∀ x, test x (P x) (S x)) ∧
      ∀ x y, x = y ∨ sites x (S x) ⊆ P y ∨ sites y (S y) ⊆ P x := by
  obtain ⟨ord, wf, ho⟩ := exists_ord_eq_type_lt α
  let past (x : α) (s : ∀ y : α, y < x → Finset G) :=
    ⋃ y : Set.Iio x, sites y.val (s y.val y.property)
  have get (x : α) (s : ∀ y : α, y < x → Finset G) : ∃ t, test x (past x s) t :=
    step x _ (union_lt hl ((mk_Iio_lt x ho).trans_le ha) _ (fun y => hf _ _))
  let pick (x : α) (s : ∀ y : α, y < x → Finset G) := (get x s).choose
  have hw : WellFounded ((· < ·) : α → α → Prop) := wellFounded_lt
  let S : α → Finset G := hw.fix (C := fun _ => Finset G) pick
  let P (x : α) := past x (fun y _ => S y)
  have inc (x y : α) (h : x < y) : sites x (S x) ⊆ P y :=
    Set.subset_iUnion (fun z : Set.Iio y => sites z.val (S z.val)) ⟨x, h⟩
  refine ⟨S, P, ?_, ?_⟩
  · intro x
    have eq : S x = pick x (fun y _ => S y) := WellFounded.fix_eq hw pick x
    rw [eq]
    exact (get x (fun y _ => S y)).choose_spec
  · intro x y
    rcases lt_trichotomy x y with h | h | h
    · exact .inr (.inl (inc x y h))
    · exact .inl h
    · exact .inr (.inr (inc y x h))

variable [Group G] {ρ : G → G → ℝ} {u E r R : ℝ} {H : Set G}

private def sites (x : Entry H) (s : Finset G) : Set G :=
  Set.range fun a : Fin x.1 × ↥s => (x.2.1 a.1 : G) * a.2.val

private def accept (ρ : G → G → ℝ) (r R E u : ℝ)
    (S : Entry H → Finset G) (P : Entry H → Set G)
    (m : ℕ) (w : Fin m → G) (v : Fin m → ℝ) : Prop :=
  Adm ρ w v ∧ ∃ (p : Fin m → H) (q : Fin m → ℚ) (s : G),
    s ∈ S ⟨m, p, q⟩ ∧ ρ s 1 ≤ u ∧
    ∀ i, ρ (w i) ((p i : G) * s) ≤ r ∧ |v i - (q i : ℝ)| < E / 4 ∧
      ∀ a ∈ P ⟨m, p, q⟩, R < ρ (w i) a

private theorem near_center (h : Bi ρ) {w p s : G}
    (hw : ρ w (p * s) ≤ r) (hs : ρ s 1 ≤ u) : ρ w p ≤ r + u := by
  have hp : ρ (p * s) p = ρ s 1 := by
    simpa only [mul_one] using h.left p s 1
  exact (h.tri w (p * s) p).trans (add_le_add hw (hp.le.trans hs))

private theorem compareLabels (h : Bi ρ) (hr : 0 < r) (hR : R < u) (hu : u ≤ E / 64)
    {a b c p : G} {x y z q : ℝ} (hab : |x - y| ≤ 2 * ρ a b)
    (hac : ρ a c < R - r) (hb : ρ b p ≤ r + u) (hc : ρ c p ≤ r + u)
    (hy : |y - q| < E / 4) (hz : |z - q| < E / 4) : |x - z| ≤ E := by
  have hcb := h.tri c p b
  rw [h.symm p b] at hcb
  have hyz := abs_sub_le y q z
  rw [abs_sub_comm q z] at hyz
  linarith only [h.nonneg a c, h.tri a c b, hcb, hb, hc, hac, hr, hR, hu, hab, hy, hz, hyz, abs_sub_le x y z]

private theorem consistent (h : Bi ρ) (hr : 0 < r) (hR : R < u) (hu : u ≤ E / 64)
    {S : Entry H → Finset G} {P : Entry H → Set G}
    (order : ∀ x y, x = y ∨ sites x (S x) ⊆ P y ∨ sites y (S y) ⊆ P x)
    (m : ℕ) (w : Fin m → G) (v : Fin m → ℝ)
    (n : ℕ) (w' : Fin n → G) (v' : Fin n → ℝ)
    (hw : accept ρ r R E u S P m w v) (hw' : accept ρ r R E u S P n w' v')
    (i : Fin m) (j : Fin n) (hd : ρ (w i) (w' j) < R - r) : |v i - v' j| ≤ E := by
  obtain ⟨ha, p, q, s, hs, hsu, hw⟩ := hw
  obtain ⟨_, p', q', t, ht, htu, hw'⟩ := hw'
  rcases order ⟨m, p, q⟩ ⟨n, p', q'⟩ with he | he | he
  · cases he
    exact compareLabels h hr hR hu (ha.2 i j) hd
      (near_center h (hw j).1 hsu) (near_center h (hw' j).1 htu)
      (hw j).2.1 (hw' j).2.1
  · have hmem : (p i : G) * s ∈ P ⟨n, p', q'⟩ := he ⟨⟨i, s, hs⟩, rfl⟩
    have hfar := (hw' j).2.2 _ hmem
    rw [h.symm (w i) (w' j)] at hd
    linarith only [hd, hfar, (hw i).1, h.tri (w' j) (w i) ((p i : G) * s)]
  · have hmem : (p' j : G) * t ∈ P ⟨m, p, q⟩ := he ⟨⟨j, t, ht⟩, rfl⟩
    have hfar := (hw i).2.2 _ hmem
    linarith only [hd, hfar, (hw' j).1, h.tri (w i) (w' j) ((p' j : G) * t)]

private def shifts (ρ : G → G → ℝ) (u R : ℝ) (x : Entry H)
    (P : Set G) (S : Finset G) : Prop :=
  ∀ y : Fin x.1 → G, ∃ s ∈ S, ρ s 1 ≤ u ∧ ∀ i, ∀ a ∈ P, R < ρ (y i * s) a

private theorem translate (h : Bi ρ) (hE : 0 < E)
    (cover : ∀ F : Finset G, ∃ b : G, ρ b 1 ≤ u ∧ ∀ x ∈ F, ∃ p ∈ H, ρ (x * b) p ≤ r)
    {S : Entry H → Finset G} {P : Entry H → Set G}
    (good : ∀ x, shifts ρ u R x (P x) (S x))
    (m : ℕ) (z : Fin m → G) (v : Fin m → ℝ) (ha : Adm ρ z v) :
    ∃ a : G, ρ a 1 ≤ 2 * u ∧ accept ρ r R E u S P m (fun i => z i * a) v := by
  classical
  obtain ⟨b, hb, hc⟩ := cover (Finset.univ.image z)
  have centers (i : Fin m) : ∃ p : H, ρ (z i * b) p ≤ r := by
    obtain ⟨p, hp, hd⟩ := hc (z i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    exact ⟨⟨p, hp⟩, hd⟩
  have labels (i : Fin m) : ∃ q : ℚ, |v i - (q : ℝ)| < E / 4 := by
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show v i - E / 4 < v i + E / 4 by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose p hp using centers
  choose q hq using labels
  obtain ⟨s, hs, hsu, hfar⟩ := good ⟨m, p, q⟩ (fun i => z i * b)
  refine ⟨b * s, ?_, ⟨ha.1, ?_⟩, p, q, s, hs, hsu, ?_⟩
  · have hbs : ρ (b * s) s = ρ b 1 := by
      simpa only [one_mul] using h.right s b 1
    rw [two_mul]
    exact (h.tri _ s _).trans (add_le_add (hbs.le.trans hb) hsu)
  · intro i j
    rw [h.right]
    exact ha.2 i j
  · intro i
    simp only [← mul_assoc]
    exact ⟨(h.right s (z i * b) (p i)).le.trans (hp i), hq i, hfar i⟩

theorem levelLaw : LevelLaw := by
  intro G inst ρ h u E hu hE avoid
  obtain ⟨r, R, lam, hr, hgap, hR, hl, ⟨H, hh, cover⟩, avoid⟩ := avoid
  have step (x : Entry H) (P : Set G) (hp : #P < lam) : ∃ S, shifts ρ u R x P S := by
    by_cases hm : 0 < x.1
    · obtain ⟨S, _, hs, hy⟩ := avoid P hp x.1 hm
      refine ⟨S, fun y => ?_⟩
      obtain ⟨s, ht, hy⟩ := hy y
      exact ⟨s, ht, hs s ht, hy⟩
    · exact ⟨{1}, fun _ => ⟨1, Finset.mem_singleton_self _, (h.self 1).le.trans hu.le,
        fun i => (hm (Nat.zero_lt_of_lt i.isLt)).elim⟩⟩
  obtain ⟨S, P, good, order⟩ := selectLists hl (entry_le hl hh) sites
    (fun _ _ => Set.finite_range _) (shifts ρ u R) step
  exact ⟨R - r, sub_pos.mpr hgap, by linarith only [hr, hR], accept ρ r R E u S P,
    fun _ _ _ hw => hw.1, translate h (by linarith only [hu, hE]) cover good,
    consistent h hr hR hE order⟩

end Amb.Levl
end

section
namespace Amb.Glue

noncomputable def err (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem err_pos (n : ℕ) : 0 < err n := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n

theorem err_anti : Antitone err := fun _ _ h =>
  pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h

theorem err_zero : err 0 = 1 := pow_zero _

theorem err_succ (n : ℕ) : err (n + 1) = err n * (1 / 2) := pow_succ _ _

theorem err_small {ε : ℝ} (h : 0 < ε) : ∃ n, err n < ε :=
  exists_pow_lt_of_lt_one h (by norm_num : (1 / 2 : ℝ) < 1)

variable {δ : ℕ → ℝ}

private noncomputable def cost (δ : ℕ → ℝ) (r : ℝ) : ℝ :=
  ⨆ n : ℕ, min (2 * err n) (2 * r / δ n)

private theorem cost_le {r b : ℝ} (h : ∀ n, min (2 * err n) (2 * r / δ n) ≤ b) :
    cost δ r ≤ b := ciSup_le h

private theorem le_cost (δ : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    min (2 * err n) (2 * r / δ n) ≤ cost δ r := by
  unfold cost
  refine le_ciSup (f := fun i : ℕ => min (2 * err i) (2 * r / δ i)) ?_ n
  refine ⟨2, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (min_le_left _ _).trans (by linarith only [err_anti (Nat.zero_le i), err_zero])

private theorem cost_nn (hd : ∀ n, 0 < δ n) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ cost δ r :=
  le_trans (le_min (mul_nonneg (by norm_num) (err_pos 0).le)
    (div_nonneg (mul_nonneg (by norm_num) hr) (hd 0).le)) (le_cost δ r 0)

private theorem cost_tri (hd : ∀ n, 0 < δ n) {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : t ≤ r + s) : cost δ t ≤ cost δ r + cost δ s := by
  apply cost_le
  intro n
  rcases le_total (2 * err n) (2 * r / δ n) with h | h
  · have h₁ := le_cost δ r n
    rw [min_eq_left h] at h₁
    exact (min_le_left _ _).trans (h₁.trans (le_add_of_nonneg_right (cost_nn hd hs)))
  rcases le_total (2 * err n) (2 * s / δ n) with k | k
  · have h₂ := le_cost δ s n
    rw [min_eq_left k] at h₂
    exact (min_le_left _ _).trans (h₂.trans (le_add_of_nonneg_left (cost_nn hd hr)))
  have h₁ := le_cost δ r n
  have h₂ := le_cost δ s n
  rw [min_eq_right h] at h₁
  rw [min_eq_right k] at h₂
  refine (min_le_right _ _).trans (le_trans ?_ (add_le_add h₁ h₂))
  rw [← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) (hd n).le

private theorem cost_small (hd : ∀ n, 0 < δ n) (ha : Antitone δ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ r, 0 ≤ r → r < d → cost δ r < ε := by
  obtain ⟨k, hk⟩ := err_small (show 0 < ε / 4 by linarith)
  refine ⟨ε * δ k / 4, div_pos (mul_pos he (hd k)) (by norm_num), ?_⟩
  intro r hr h
  refine lt_of_le_of_lt (cost_le (b := ε / 2) ?_) (by linarith)
  intro n
  rcases le_total n k with l | l
  · refine (min_le_right _ _).trans ((div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num) hr) (hd k) (ha l)).trans ?_)
    rw [div_le_iff₀ (hd k)]
    linarith only [h]
  exact (min_le_left _ _).trans (by linarith only [err_anti l, hk])

private theorem compatible (hd : ∀ n, 0 < δ n) {v w r : ℝ} {N M : ℕ}
    (hv : |v| ≤ 1) (hw : |w| ≤ 1) (hr : 0 ≤ r)
    (hc : ∀ i, i ≤ N → i ≤ M → r < δ i → |v - w| ≤ err i) :
    |v - w| ≤ err N + err M + cost δ r := by
  have step (i : ℕ) (hi : i ≤ min N M) (h : |v - w| ≤ 2 * err i) :
      |v - w| ≤ cost δ r ∨ |v - w| ≤ err i := by
    rcases lt_or_ge r (δ i) with hlt | hge
    · exact Or.inr (hc i (le_min_iff.mp hi).1 (le_min_iff.mp hi).2 hlt)
    left
    refine le_trans (le_min h ?_) (le_cost δ r i)
    have hb : |v - w| ≤ 2 := by linarith only [h, err_anti (Nat.zero_le i), err_zero]
    exact hb.trans ((le_div_iff₀ (hd i)).mpr (by linarith only [hge]))
  have aux (i : ℕ) (hi : i ≤ min N M) : |v - w| ≤ cost δ r ∨ |v - w| ≤ err i := by
    induction i with
    | zero =>
      apply step 0 hi
      rw [err_zero]
      exact abs_sub_le_iff.mpr (by constructor <;> linarith [abs_le.mp hv, abs_le.mp hw])
    | succ i ih =>
      rcases ih (Nat.le_of_succ_le hi) with h | h
      · exact Or.inl h
      exact step _ hi (by rw [err_succ]; linarith only [h])
  have hn := err_pos N
  have hm := err_pos M
  have hp := cost_nn hd hr
  rcases aux (min N M) le_rfl with h | h
  · linarith
  rcases min_choice N M with e | e <;> rw [e] at h <;> linarith

variable {G : Type} [Group G] {ρ : G → G → ℝ}

theorem extend (B : Bi ρ) (hd : ∀ n, 0 < δ n) (ha : Antitone δ)
    (P : ℕ → G → ℝ → Prop) (bound : ∀ n z v, P n z v → |v| ≤ 1)
    (close : ∀ N z v M y w, P N z v → P M y w →
      ∀ i, i ≤ N → i ≤ M → ρ z y < δ i → |v - w| ≤ err i) :
    ∃ h : G → ℝ, (∀ x, |h x| ≤ 1) ∧
      (∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ x y, ρ x y < d → |h x - h y| < ε) ∧
      ∀ n z v, P n z v → |h z - v| ≤ err n := by
  let S (x : G) : Set ℝ := {b | b = -1 ∨ ∃ n z v, P n z v ∧ b = v - err n - cost δ (ρ x z)}
  let h (x : G) := sSup (S x)
  have bot (x : G) : (-1 : ℝ) ∈ S x := Or.inl rfl
  have upper (x : G) : (1 : ℝ) ∈ upperBounds (S x) := by
    rintro b (rfl | ⟨n, z, v, p, rfl⟩)
    · norm_num
    exact (sub_le_self _ (cost_nn hd (B.nonneg x z))).trans
      ((sub_le_self _ (err_pos n).le).trans (abs_le.mp (bound n z v p)).2)
  have below (x : G) (b : ℝ) (hb : b ∈ S x) : b ≤ h x := le_csSup ⟨1, upper x⟩ hb
  have above (x : G) (b : ℝ) (hb : ∀ a ∈ S x, a ≤ b) : h x ≤ b :=
    csSup_le ⟨-1, bot x⟩ hb
  have diff (x y : G) : h x - h y ≤ cost δ (ρ x y) := by
    apply sub_le_iff_le_add.mpr
    apply above
    rintro b (rfl | ⟨n, z, v, p, rfl⟩)
    · exact (below y _ (bot y)).trans (le_add_of_nonneg_left (cost_nn hd (B.nonneg x y)))
    have hy := below y _ (Or.inr ⟨n, z, v, p, rfl⟩)
    have ht := cost_tri hd (B.nonneg y x) (B.nonneg x z) (B.tri y x z)
    rw [B.symm y x] at ht
    linarith only [hy, ht]
  refine ⟨h, fun x => abs_le.mpr ⟨below x _ (bot x), above x 1 (upper x)⟩, ?_, ?_⟩
  · intro ε he
    obtain ⟨d, hp, hs⟩ := cost_small hd ha he
    refine ⟨d, hp, fun x y hxy => lt_of_le_of_lt ?_ (hs _ (B.nonneg x y) hxy)⟩
    exact abs_sub_le_iff.mpr ⟨diff x y, by rw [B.symm x y]; exact diff y x⟩
  intro n z v p
  apply abs_sub_le_iff.mpr
  constructor
  · apply sub_le_iff_le_add.mpr
    apply above
    rintro b (rfl | ⟨m, y, w, q, rfl⟩)
    · linarith only [(abs_le.mp (bound n z v p)).1, err_pos n]
    have hc := compatible hd (bound n z v p) (bound m y w q) (B.nonneg z y)
      (close n z v m y w p q)
    linarith only [(abs_sub_le_iff.mp hc).2]
  have hz := below z _ (Or.inr ⟨n, z, v, p, rfl⟩)
  have hz0 : cost δ (ρ z z) ≤ 0 := by
    rw [B.self]
    exact cost_le fun i => (min_le_right _ _).trans (by rw [mul_zero, zero_div])
  linarith only [hz, hz0]

end Amb.Glue
end

section
namespace Amb.Glue

variable {G : Type} [Group G] {ρ : G → G → ℝ}

private structure Stage (ρ : G → G → ℝ) (n : ℕ) where
  u : ℝ
  g : ℝ
  pos : 0 < g
  small : g < u
  cap : u ≤ err n / 64
  mark : G → ℝ → Prop
  shift : ∀ m (z : Fin m → G) (v : Fin m → ℝ), Adm ρ z v →
    ∃ a : G, ρ a 1 ≤ 2 * u ∧ ∀ i, mark (z i * a) (v i)
  near : ∀ x v y w, mark x v → mark y w → ρ x y < g → |v - w| ≤ err n

private theorem stages
    (L : ∀ u E : ℝ, 0 < u → u ≤ 1 / 4 → u ≤ E / 64 → Level ρ u E) :
    ∃ s : ∀ n, Stage ρ n, ∀ n, (s (n + 1)).u = (s n).g / 32 := by
  have make (n : ℕ) (u : ℝ) (hu : 0 < u) (hc : u ≤ err n / 64) :
      ∃ t : Stage ρ n, t.u = u := by
    have h4 : u ≤ 1 / 4 := by linarith only [hc, err_anti (Nat.zero_le n), err_zero]
    obtain ⟨g, hg, hgu, A, _, hs, hn⟩ := L u (err n) hu h4 hc
    let mark (x : G) (v : ℝ) := ∃ m z w, A m z w ∧ ∃ i, z i = x ∧ w i = v
    refine ⟨⟨u, g, hg, hgu, hc, mark, ?_, ?_⟩, rfl⟩
    · intro m z v h
      obtain ⟨a, ha, p⟩ := hs m z v h
      exact ⟨a, ha, fun i => ⟨m, fun j => z j * a, v, p, i, rfl, rfl⟩⟩
    rintro x v y w ⟨m, z, f, p, i, rfl, rfl⟩ ⟨k, z', f', q, j, rfl, rfl⟩ h
    exact hn m z f k z' f' p q i j h
  have nextStage (n : ℕ) (t : Stage ρ n) : ∃ t' : Stage ρ (n + 1), t'.u = t.g / 32 := by
    apply make
    · exact div_pos t.pos (by norm_num)
    rw [err_succ]
    linarith only [t.small, t.cap, t.pos]
  obtain ⟨t, _⟩ := make 0 (1 / 64) (by norm_num) (by rw [err_zero])
  let s : ∀ n, Stage ρ n := Nat.rec (motive := fun n => Stage ρ n) t
    (fun n a => (nextStage n a).choose)
  exact ⟨s, fun n => (nextStage n (s n)).choose_spec⟩

-- At depth N reserve g_N / 8 for future shifts in every earlier bound.
private def Site (s : ∀ n, Stage ρ n) (N : ℕ) (z : G) (v : ℝ) : Prop :=
  |v| ≤ 1 ∧ ∀ n, n ≤ N → ∃ y, (s n).mark y v ∧
    ρ z y + (s N).g / 8 ≤ (s n).g / 8

private theorem realize (B : Bi ρ) (s : ∀ n, Stage ρ n)
    (hs : ∀ n, (s (n + 1)).u = (s n).g / 32)
    {m : ℕ} (z : Fin m → G) (v : Fin m → ℝ) (hv : Adm ρ z v) (N : ℕ) :
    ∃ a : G, ∀ i, Site s N (z i * a) (v i) := by
  induction N with
  | zero =>
    obtain ⟨a, _, ha⟩ := (s 0).shift m z v hv
    refine ⟨a, fun i => ⟨hv.1 i, ?_⟩⟩
    intro n hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    exact ⟨_, ha i, by rw [B.self, zero_add]⟩
  | succ N ih =>
    obtain ⟨a, ha⟩ := ih
    have adm : Adm ρ (fun i => z i * a) v :=
      ⟨hv.1, fun i j => by rw [B.right]; exact hv.2 i j⟩
    obtain ⟨b, hb, hm⟩ := (s (N + 1)).shift m _ v adm
    refine ⟨a * b, fun i => ?_⟩
    rw [← mul_assoc]
    refine ⟨hv.1 i, ?_⟩
    intro n hn
    rcases Nat.eq_or_lt_of_le hn with rfl | hlt
    · exact ⟨_, hm i, by rw [B.self, zero_add]⟩
    obtain ⟨y, hy, hd⟩ := (ha i).2 n (Nat.le_of_lt_succ hlt)
    refine ⟨y, hy, ?_⟩
    have move := B.left (z i * a) b 1
    rw [mul_one] at move
    linarith only [B.tri (z i * a * b) (z i * a) y, move, hd, hb, hs N,
      (s (N + 1)).small, (s N).pos]

private theorem nearby (B : Bi ρ) (s : ∀ n, Stage ρ n) (N : ℕ) (z : G) (v : ℝ)
    (M : ℕ) (y : G) (w : ℝ) (p : Site s N z v) (q : Site s M y w)
    (i : ℕ) (hi : i ≤ N) (hj : i ≤ M) (h : ρ z y < (s i).g / 2) :
    |v - w| ≤ err i := by
  obtain ⟨x, hx, hd⟩ := p.2 i hi
  obtain ⟨t, ht, he⟩ := q.2 i hj
  apply (s i).near x v t w hx ht
  linarith only [B.tri x z t, B.tri z y t, B.symm x z, h, hd, he, (s N).pos,
    (s M).pos, (s i).pos]

theorem glueLaw : GlueLaw := by
  intro G inst ρ B _ L
  obtain ⟨s, hs⟩ := stages L
  let δ (n : ℕ) := (s n).g / 2
  have hd (n : ℕ) : 0 < δ n := div_pos (s n).pos (by norm_num)
  have ha : Antitone δ := by
    apply antitone_nat_of_succ_le
    intro n
    unfold δ
    linarith only [hs n, (s (n + 1)).small, (s n).pos]
  obtain ⟨h, hb, hu, hp⟩ := extend B hd ha (Site s) (fun _ _ _ p => p.1) (nearby B s)
  refine ⟨h, hb, hu, ?_⟩
  intro f hf F ε he
  obtain ⟨N, hn⟩ := err_small he
  let e := Fintype.equivFin ↥F
  let z (i : Fin (Fintype.card ↥F)) : G := e.symm i
  have hv : Adm ρ z (fun i => f (z i)) :=
    ⟨fun i => hf.1 _, fun i j => hf.2 _ _⟩
  obtain ⟨a, hsite⟩ := realize B s hs z _ hv N
  refine ⟨a, ?_⟩
  intro x hx
  have hzx : z (e ⟨x, hx⟩) = x := congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  have p := hsite (e ⟨x, hx⟩)
  rw [hzx] at p
  exact lt_of_le_of_lt (hp _ _ _ p) hn

end Amb.Glue
end

/-- Groups with small invariant neighbourhoods are precompact or ambitable. -/
theorem OMA.solution : OMA.R_arxiv_2606_06000_R3.H1 :=
  Amb.Site.siteLaw fun G _ ρ hρ h1 hn =>
    Amb.goodLaw Amb.Maxi.maxLaw Amb.Avoi.avoidLaw Amb.Levl.levelLaw Amb.Glue.glueLaw G ρ hρ h1 hn
