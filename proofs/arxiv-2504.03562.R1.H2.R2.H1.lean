import OMAReductions.R_arxiv_2504_03562_R1_H2_R2

/- The joint graph is a closed subspace of X × Y. If the second projection controls the first, invert it on its closed range. The solution operator is A composed with its adjoint, where A recovers the first coordinate. -/
noncomputable section

namespace Hormander

open Set MeasureTheory OMA.S_arxiv_2504_03562
open scoped ContDiff ComplexConjugate InnerProductSpace NNReal

section Abstract

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

def Weak (G : Submodule ℂ (X × Y)) (f u : X) : Prop :=
  ∃ y : Y, (u,y) ∈ G ∧ ∀ z ∈ G, ⟪z.2,y⟫_ℂ = ⟪z.1,f⟫_ℂ

theorem solve [CompleteSpace X] [CompleteSpace Y] (G : Submodule ℂ (X × Y))
    (hG : IsClosed (G : Set (X × Y)))
    (bound : ∃ C : ℝ≥0, ∀ z ∈ G, ‖z.1‖ ≤ C * ‖z.2‖) :
    ∃ N : X →L[ℂ] X, ∀ f u, Weak G f u ↔ N f = u := by
  obtain ⟨C,hC⟩ := bound
  let : CompleteSpace G := hG.completeSpace_coe
  let D : G →L[ℂ] Y := (ContinuousLinearMap.snd ℂ X Y).comp G.subtypeL
  have hd : AntilipschitzWith (max C 1) D := by
    apply D.antilipschitz_of_bound
    intro z
    change max ‖z.val.1‖ ‖z.val.2‖ ≤ (↑(max C 1) : ℝ) * ‖z.val.2‖
    rw [NNReal.coe_max, NNReal.coe_one]
    exact max_le ((hC _ z.property).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (norm_nonneg _))) (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
  have hr : IsClosed (D.range : Set Y) := hd.isClosed_range D.uniformContinuous
  let : CompleteSpace D.range := hr.completeSpace_coe
  let e : G ≃L[ℂ] D.range := ContinuousLinearEquiv.ofBijective D.rangeRestrict
    (LinearMap.ker_eq_bot.mpr fun _ _ h => hd.injective (congrArg Subtype.val h))
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩))
  let A : D.range →L[ℂ] X :=
    ((ContinuousLinearMap.fst ℂ X Y).comp G.subtypeL).comp e.symm.toContinuousLinearMap
  have hA (z : G) : A (e z) = z.val.1 := by
    change (e.symm (e z)).val.1 = _
    rw [e.symm_apply_apply]
  refine ⟨A.comp (ContinuousLinearMap.adjoint A),fun f u => ?_⟩
  let y := ContinuousLinearMap.adjoint A f
  have hy (z : G) : ⟪z.val.2,y.val⟫_ℂ = ⟪z.val.1,f⟫_ℂ := by
    change ⟪e z,ContinuousLinearMap.adjoint A f⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right,hA]
  constructor
  · rintro ⟨w,hw,he⟩
    let x : G := ⟨(u,w),hw⟩
    have eq : y = e x := by
      apply ext_inner_left ℂ
      intro v
      obtain ⟨z,rfl⟩ := e.surjective v
      exact (hy z).trans (he _ z.property).symm
    change A y = u
    rw [eq,hA]
  · rintro rfl
    refine ⟨y.val,?_,fun z hz => hy ⟨z,hz⟩⟩
    have he : (e.symm y).val.2 = y.val := congrArg Subtype.val (e.apply_symm_apply y)
    change ((e.symm y).val.1,y.val) ∈ G
    rw [← he]
    exact (e.symm y).property

end Abstract

section Constraints
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
structure Constraint (P : X → Prop) : Prop where
 zero : P 0
 add : ∀ {x y}, P x → P y → P (x + y)
 smul : ∀ (c : ℂ) {x}, P x → P (c • x)
 closed : IsClosed {x | P x}
def Constraint.space {P : X → Prop} (h : Constraint P) : Submodule ℂ X where
 carrier := {x | P x}
 zero_mem' := h.zero
 add_mem' := h.add
 smul_mem' := h.smul
theorem Constraint.both {P Q : X → Prop} (hp : Constraint P) (hq : Constraint Q) :
   Constraint (fun x => P x ∧ Q x) :=
 ⟨⟨hp.zero,hq.zero⟩,fun a b => ⟨hp.add a.1 b.1,hq.add a.2 b.2⟩,
   fun c _ a => ⟨hp.smul c a.1,hq.smul c a.2⟩,hp.closed.inter hq.closed⟩
theorem Constraint.all {ι : Sort*} {P : X → ι → Prop}
   (h : ∀ i, Constraint (fun x => P x i)) : Constraint (fun x => ∀ i, P x i) := by
 refine ⟨fun i => (h i).zero,fun a b i => (h i).add (a i) (b i),
   fun c _ a i => (h i).smul c (a i),?_⟩
 rw [Set.ofPred_forall]
 exact isClosed_iInter fun i => (h i).closed
theorem Constraint.eq {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
   (A B : X →L[ℂ] Y) : Constraint (fun x => A x = B x) := by
 refine ⟨by simp,?_,?_,isClosed_eq A.continuous B.continuous⟩
 · intro x y hx hy
   rw [map_add,map_add,hx,hy]
 · intro c x hx
   rw [map_smul,map_smul,hx]
end Constraints
variable {n : ℕ}
abbrev Idx (n : ℕ) := Finset (Fin n)
abbrev ScalarL2 (Ω : Set (E n)) := Lp ℂ 2 (volume.restrict Ω)
abbrev H (Ω : Set (E n)) := PiLp 2 (fun _ : Idx n => ScalarL2 Ω)
abbrev Energy (Ω : Set (E n)) := WithLp 2 (H Ω × H Ω)
abbrev Triple (Ω : Set (E n)) := H Ω × Energy Ω
def Rep {Ω : Set (E n)} (x : H Ω) (u : Form n) : Prop :=
 ∀ J, x J =ᵐ[volume.restrict Ω] u J
def raw {Ω : Set (E n)} (x : H Ω) : Form n := fun J => ⇑(x J)
theorem rep_raw {Ω : Set (E n)} (x : H Ω) : Rep x (raw x) :=
 fun _ => Filter.EventuallyEq.rfl
def pack (Ω : Set (E n)) (u : Form n) : H Ω := by
 classical
 exact WithLp.toLp 2 fun J => if h : MemLp (u J) 2 (volume.restrict Ω) then h.toLp _ else 0
theorem rep_pack {Ω : Set (E n)} {q : ℕ} {u : Form n} (hu : squareIntegrableForm Ω q u) :
   Rep (pack Ω u) u := by
 intro J
 simp only [pack,WithLp.ofLp_toLp,dif_pos (hu.1 J)]
 exact (hu.1 J).coeFn_toLp
theorem Rep.pair {Ω : Set (E n)} {x y : H Ω} {u v : Form n} (hx : Rep x u) (hy : Rep y v) :
   pairing Ω u v = ⟪y,x⟫_ℂ := by
 rw [pairing,PiLp.inner_apply]
 refine Finset.sum_congr rfl fun J _ => ?_
 rw [L2.inner_def]
 apply integral_congr_ae
 filter_upwards [hx J,hy J] with z h1 h2
 rw [RCLike.inner_apply,h1,h2]
def Degree {Ω : Set (E n)} (q : ℕ) (x : H Ω) : Prop := ∀ J : Idx n, J.card ≠ q → x J = 0
theorem Rep.degree {Ω : Set (E n)} {x : H Ω} {u : Form n} (hx : Rep x u) (q : ℕ) :
   squareIntegrableForm Ω q u ↔ Degree q x := by
 have hz := Lp.coeFn_zero ℂ 2 (volume.restrict Ω)
 constructor
 · intro hu J hj
   have he : u J =ᵐ[volume.restrict Ω] (0 : E n → ℂ) := hu.2 J hj
   exact Lp.ext ((hx J).trans (he.trans hz.symm))
 · intro h
   refine ⟨fun J => (Lp.memLp (x J)).ae_eq (hx J),fun J hj => ?_⟩
   have e := (hx J).symm
   rw [h J hj] at e
   exact e.trans hz
def test (Ω : Set (E n)) (φ : E n → ℂ) : ScalarL2 Ω →L[ℂ] ℂ := by
 classical
 exact if h : MemLp φ 2 (volume.restrict Ω) then innerSL ℂ (h.star.toLp _) else 0
theorem test_apply {Ω : Set (E n)} {φ : E n → ℂ} (hφ : MemLp φ 2 (volume.restrict Ω))
   {x : ScalarL2 Ω} {u : E n → ℂ} (h : x =ᵐ[volume.restrict Ω] u) :
   test Ω φ x = ∫ z in Ω, u z * φ z := by
 rw [test,dif_pos hφ,innerSL_apply_apply,L2.inner_def]
 apply integral_congr_ae
 filter_upwards [h,hφ.star.coeFn_toLp] with z hx hy
 rw [RCLike.inner_apply,hx,hy]
 change u z * conj (conj (φ z)) = _
 rw [starRingEnd_self_apply]
theorem test_deriv (Ω : Set (E n)) {φ : E n → ℂ} (hc : ContDiff ℝ ∞ φ)
   (hs : HasCompactSupport φ) (j : Fin n) : MemLp (dbarCoeff j φ) 2 (volume.restrict Ω) := by
 have hd := hc.continuous_fderiv (by simp)
 apply Continuous.memLp_of_hasCompactSupport
 · unfold dbarCoeff
   fun_prop
 · apply hs.mono'
   intro z hz
   by_contra hn
   exact hz (by simp [dbarCoeff,fderiv_of_notMem_tsupport ℝ hn])

def coord (Ω : Set (E n)) (J : Idx n) : H Ω →L[ℂ] ScalarL2 Ω :=
 PiLp.proj 2 (fun _ : Idx n => ScalarL2 Ω) J
def rhs (Ω : Set (E n)) (J : Idx n) (φ : E n → ℂ) : H Ω →L[ℂ] ℂ :=
 -(∑ j ∈ J, ((-1 : ℂ) ^ (J.filter (fun k => k < j)).card) •
   (test Ω (dbarCoeff j φ)).comp (coord Ω (J.erase j)))
def Maximal {Ω : Set (E n)} (q : ℕ) (x y : H Ω) : Prop :=
 Degree q x ∧ Degree (q+1) y ∧
   ∀ J : Idx n, J.card = q+1 → ∀ φ : E n → ℂ,
     ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
       test Ω φ (y J) = rhs Ω J φ x
def Adjoint {Ω : Set (E n)} (q : ℕ) (x a : H Ω) : Prop :=
 Degree q x ∧ Degree (q-1) a ∧
   ∀ v w : Form n, dbarGraph Ω (q-1) v w →
     ⟪pack Ω w,x⟫_ℂ = ⟪pack Ω v,a⟫_ℂ
theorem rhs_apply {Ω : Set (E n)} {x : H Ω} {u : Form n} (hx : Rep x u)
   (J : Idx n) {φ : E n → ℂ} (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
   rhs Ω J φ x = -(∑ j ∈ J, ((-1 : ℂ) ^ (J.filter (fun k => k < j)).card) *
     ∫ z in Ω, u (J.erase j) z * dbarCoeff j φ z) := by
 simp only [rhs,neg_apply,sum_apply,smul_apply,
   ContinuousLinearMap.comp_apply,smul_eq_mul]
 congr 1
 refine Finset.sum_congr rfl fun j _ => ?_
 exact congrArg (_ * ·) (test_apply (test_deriv Ω hc hs j) (hx (J.erase j)))
theorem Rep.maximal {Ω : Set (E n)} {x y : H Ω} {u w : Form n}
   (hx : Rep x u) (hy : Rep y w) (q : ℕ) :
   dbarGraph Ω q u w ↔ Maximal q x y := by
 rw [dbarGraph,Maximal,hx.degree,hy.degree]
 refine and_congr_right fun _ => and_congr_right fun _ => ?_
 refine forall_congr' fun J => imp_congr_right fun _ =>
   forall_congr' fun φ => imp_congr_right fun hc => imp_congr_right fun hs =>
     imp_congr_right fun _ => ?_
 rw [rhs_apply hx J hc hs,test_apply (hc.continuous.memLp_of_hasCompactSupport hs) (hy J)]
theorem Rep.adjoint {Ω : Set (E n)} {x y : H Ω} {u a : Form n}
   (hx : Rep x u) (hy : Rep y a) (q : ℕ) :
   adjointGraph Ω q u a ↔ Adjoint q x y := by
 rw [adjointGraph,Adjoint,hx.degree,hy.degree]
 refine and_congr_right fun _ => and_congr_right fun _ => ?_
 refine forall_congr' fun v => forall_congr' fun w => imp_congr_right fun h => ?_
 rw [(rep_pack h.2.1).pair hx,(rep_pack h.1).pair hy,
   ← inner_conj_symm (pack Ω w) x,← inner_conj_symm (pack Ω v) y]
 exact (starRingEnd ℂ).injective.eq_iff.symm
def Joint (Ω : Set (E n)) (q : ℕ) (z : Triple Ω) : Prop :=
 Maximal q z.1 z.2.ofLp.1 ∧ Adjoint q z.1 z.2.ofLp.2
section Closed
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {Ω : Set (E n)}
theorem degree_closed (q : ℕ) (U : X →L[ℂ] H Ω) :
   Constraint (fun z => Degree q (U z)) := by
 unfold Degree
 refine Constraint.all fun J => Constraint.all fun _ => ?_
 exact Constraint.eq ((coord Ω J).comp U) 0
theorem maximal_closed (q : ℕ) (U D : X →L[ℂ] H Ω) :
   Constraint (fun z => Maximal q (U z) (D z)) := by
 unfold Maximal
 refine (degree_closed q U).both ((degree_closed (q+1) D).both ?_)
 refine Constraint.all fun J => Constraint.all fun _ => Constraint.all fun φ =>
   Constraint.all fun _ => Constraint.all fun _ => Constraint.all fun _ => ?_
 exact Constraint.eq ((test Ω φ).comp ((coord Ω J).comp D)) ((rhs Ω J φ).comp U)
theorem adjoint_closed (q : ℕ) (U A : X →L[ℂ] H Ω) :
   Constraint (fun z => Adjoint q (U z) (A z)) := by
 unfold Adjoint
 refine (degree_closed q U).both ((degree_closed (q-1) A).both ?_)
 refine Constraint.all fun v => Constraint.all fun w => Constraint.all fun _ => ?_
 exact Constraint.eq ((innerSL ℂ (pack Ω w)).comp U) ((innerSL ℂ (pack Ω v)).comp A)
theorem joint_closed (Ω : Set (E n)) (q : ℕ) : Constraint (Joint Ω q) := by
 let U := ContinuousLinearMap.fst ℂ (H Ω) (Energy Ω)
 let V := (WithLp.prodContinuousLinearEquiv 2 ℂ (H Ω) (H Ω)).toContinuousLinearMap.comp
   (ContinuousLinearMap.snd ℂ (H Ω) (Energy Ω))
 exact (maximal_closed q U ((ContinuousLinearMap.fst ℂ (H Ω) (H Ω)).comp V)).both
   (adjoint_closed q U ((ContinuousLinearMap.snd ℂ (H Ω) (H Ω)).comp V))
end Closed
def graph (Ω : Set (E n)) (q : ℕ) : Submodule ℂ (Triple Ω) := (joint_closed Ω q).space

theorem Rep.weak {Ω : Set (E n)} {f u : Form n} {b x : H Ω} (hb : Rep b f) (hx : Rep x u)
   (q : ℕ) : neumannSolution Ω q f u ↔ Weak (graph Ω q) b x := by
 constructor
 · rintro ⟨du,au,hd,ha,hv⟩
   have rd := rep_pack hd.2.1
   have ra := rep_pack ha.2.1
   refine ⟨WithLp.toLp 2 (pack Ω du,pack Ω au),
     ⟨(hx.maximal rd q).mp hd,(hx.adjoint ra q).mp ha⟩,?_⟩
   intro z hz
   change Joint Ω q z at hz
   have rv := rep_raw z.1
   have rw' := rep_raw z.2.ofLp.1
   have rc := rep_raw z.2.ofLp.2
   have he := hv _ _ _ ((rv.maximal rw' q).mpr hz.1) ((rv.adjoint rc q).mpr hz.2)
   rw [rd.pair rw',ra.pair rc,hb.pair rv] at he
   rw [WithLp.prod_inner_apply]
   exact he
 · rintro ⟨y,hy,hv⟩
   change Joint Ω q (x,y) at hy
   have rd := rep_raw y.ofLp.1
   have ra := rep_raw y.ofLp.2
   refine ⟨_,_,(hx.maximal rd q).mpr hy.1,(hx.adjoint ra q).mpr hy.2,?_⟩
   intro v dv av hd ha
   have rv := rep_pack hd.1
   have rw' := rep_pack hd.2.1
   have rc := rep_pack ha.2.1
   let z : Triple Ω := (pack Ω v,WithLp.toLp 2 (pack Ω dv,pack Ω av))
   have hz : Joint Ω q z := ⟨(rv.maximal rw' q).mp hd,(rv.adjoint rc q).mp ha⟩
   have he := hv z hz
   rw [WithLp.prod_inner_apply] at he
   rw [rd.pair rw',ra.pair rc,hb.pair rv]
   exact he

abbrev Ambient (n : ℕ) := Idx n → AmbientL2 n
def restrictOne (Ω : Set (E n)) : AmbientL2 n →L[ℂ] ScalarL2 Ω :=
 LpToLpRestrictCLM (E n) ℂ ℂ volume 2 Ω
def extendOne (Ω : Set (E n)) : ScalarL2 Ω →L[ℂ] AmbientL2 n :=
 ContinuousLinearMap.adjoint (restrictOne Ω)
theorem extendOne_ae {Ω : Set (E n)} (hm : MeasurableSet Ω) (x : ScalarL2 Ω) :
   extendOne Ω x =ᵐ[volume] Ω.indicator (⇑x) := by
 have hi : MemLp (Ω.indicator (⇑x)) 2 volume :=
   (memLp_indicator_iff_restrict hm).mpr (Lp.memLp x)
 suffices he : extendOne Ω x = hi.toLp _ by
   rw [he]
   exact hi.coeFn_toLp
 apply ext_inner_left ℂ
 intro y
 rw [extendOne,ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
 calc
   _ = ∫ z in Ω, ⟪y z,x z⟫_ℂ := by
     apply integral_congr_ae
     filter_upwards [LpToLpRestrictCLM_coeFn ℂ Ω y] with z hz
     rw [restrictOne,hz]
   _ = _ := by
     rw [← integral_indicator hm]
     apply integral_congr_ae
     filter_upwards [hi.coeFn_toLp] with z hz
     rw [hz]
     by_cases h : z ∈ Ω <;> simp [h]
def output (Ω : Set (E n)) : H Ω →L[ℂ] Ambient n :=
 ContinuousLinearMap.pi fun J => (extendOne Ω).comp (coord Ω J)
theorem output_rep {Ω : Set (E n)} (hm : MeasurableSet Ω) (x : H Ω) :
   Rep x (fun J => ⇑(output Ω x J)) := by
 intro J
 have he : extendOne Ω (x J) =ᵐ[volume.restrict Ω] Ω.indicator (⇑(x J)) :=
   ae_restrict_of_ae (extendOne_ae hm (x J))
 exact (he.trans (indicator_ae_eq_restrict hm)).symm
def input (Ω : Set (E n)) (q : ℕ) : Ambient n →L[ℂ] H Ω :=
 (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Idx n => ScalarL2 Ω)).symm.toContinuousLinearMap.comp
   (ContinuousLinearMap.pi fun J : Idx n => if J.card = q then
     (restrictOne Ω).comp (ContinuousLinearMap.proj J) else 0)
def data (q : ℕ) (g : Ambient n) : Form n := fun J => if J.card = q then ⇑(g J) else 0
theorem input_rep (Ω : Set (E n)) (q : ℕ) (g : Ambient n) : Rep (input Ω q g) (data q g) := by
 intro J
 change ((if J.card = q then (restrictOne Ω).comp
   (ContinuousLinearMap.proj J : Ambient n →L[ℂ] AmbientL2 n) else 0) g : ScalarL2 Ω)
     =ᵐ[volume.restrict Ω] (if J.card = q then ⇑(g J) else 0)
 by_cases h : J.card = q
 · rw [if_pos h,if_pos h]
   exact LpToLpRestrictCLM_coeFn ℂ Ω (g J)
 · rw [if_neg h,if_neg h]
   exact Lp.coeFn_zero ℂ 2 _
theorem input_eq {Ω : Set (E n)} {q : ℕ} {g : Ambient n} {f : Form n}
   (hf : squareIntegrableForm Ω q f) (hg : ∀ J, g J =ᵐ[volume.restrict Ω] f J) :
   Rep (input Ω q g) f := by
 intro J
 apply (input_rep Ω q g J).trans
 unfold data
 split
 · exact hg J
 · exact Filter.EventuallyEq.symm (hf.2 J ‹_›)

def BasicEstimate (Ω : Set (E n)) (q : ℕ) : Prop :=
 ∃ C : ℝ, 0 ≤ C ∧ ∀ u du au : Form n, dbarGraph Ω q u du → adjointGraph Ω q u au →
   (pairing Ω u u).re ≤ C * ((pairing Ω du du).re + (pairing Ω au au).re)
theorem graph_bound {Ω : Set (E n)} {q : ℕ} (h : BasicEstimate Ω q) :
   ∃ C : ℝ≥0, ∀ z ∈ graph Ω q, ‖z.1‖ ≤ C * ‖z.2‖ := by
 obtain ⟨C,hC,h⟩ := h
 refine ⟨⟨Real.sqrt C,Real.sqrt_nonneg C⟩,?_⟩
 intro z hz
 change Joint Ω q z at hz
 have hx := rep_raw z.1
 have hd := rep_raw z.2.ofLp.1
 have ha := rep_raw z.2.ofLp.2
 have he := h _ _ _ ((hx.maximal hd q).mpr hz.1) ((hx.adjoint ha q).mpr hz.2)
 rw [hx.pair hx,hd.pair hd,ha.pair ha] at he
 simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
   Complex.ofReal_re] at he
 change ‖z.1‖ ≤ Real.sqrt C * ‖z.2‖
 apply le_of_sq_le_sq _ (by positivity)
 rw [mul_pow,Real.sq_sqrt hC,WithLp.prod_norm_sq_eq_of_L2]
 exact he
def Result (Ω : Set (E n)) (q : ℕ) : Prop :=
 ∃ T : Ambient n →L[ℂ] Ambient n,
   (∀ g : Ambient n, neumannSolution Ω q (data q g) (fun J => ⇑(T g J))) ∧
   ∀ (g : Ambient n) (f u : Form n), squareIntegrableForm Ω q f →
     (∀ J, g J =ᵐ[volume.restrict Ω] f J) →
     neumannSolution Ω q f u → ∀ J, T g J =ᵐ[volume.restrict Ω] u J
theorem of_graph_bound {Ω : Set (E n)} {q : ℕ} (hm : MeasurableSet Ω)
   (bound : ∃ C : ℝ≥0, ∀ z ∈ graph Ω q, ‖z.1‖ ≤ C * ‖z.2‖) : Result Ω q := by
 obtain ⟨N,hN⟩ := solve (graph Ω q) (joint_closed Ω q).closed bound
 refine ⟨(output Ω).comp (N.comp (input Ω q)),fun g => ?_,?_⟩
 · exact ((input_rep Ω q g).weak (output_rep hm (N (input Ω q g))) q).mpr
     ((hN _ _).mpr rfl)
 · intro g f u hf hg hu J
   obtain ⟨du,au,hd,ha,hv⟩ := hu
   have hu' := rep_pack hd.1
   have he := (hN _ _).mp (((input_eq hf hg).weak hu' q).mp ⟨du,au,hd,ha,hv⟩)
   have hrep := output_rep hm (N (input Ω q g)) J
   exact hrep.symm.trans (he.symm ▸ hu' J)
theorem of_estimate {Ω : Set (E n)} {q : ℕ} (hm : MeasurableSet Ω)
   (h : BasicEstimate Ω q) : Result Ω q := of_graph_bound hm (graph_bound h)
def HormanderEstimate : Prop :=
 ∀ (n : ℕ), 1 ≤ n → ∀ Ω : Set (E n), IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
   pseudoconvex Ω → ∀ q : ℕ, 1 ≤ q → q ≤ n → BasicEstimate Ω q
theorem reduction (estimate : HormanderEstimate) : OMA.R_arxiv_2504_03562_R1_H2_R2.H1 := by
 intro n hn Ω ho hc hb hp q hq hqn
 exact of_estimate ho.measurableSet (estimate n hn Ω ho hc hb hp q hq hqn)

open FourierTransform
open scoped Real SchwartzMap
section Plancherel
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
 [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
theorem fourier_ae {f : V → ℂ} (hf : MemLp f 2 volume) (hi : Integrable f) :
   (𝓕 (hf.toLp f) : Lp ℂ 2 volume) =ᵐ[volume] 𝓕 f := by
 have hc : Continuous (𝓕 f) :=
   VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
     (innerSL ℝ).continuous₂ hi
 apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
   hc.locallyIntegrable
 intro g hgc hgs
 have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgs.comp_left rfl
 have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
 let ψ := hg₁.toSchwartzMap hg₂
 calc
   _ = Lp.toTemperedDistribution (𝓕 (hf.toLp f)) ψ := by
     rw [Lp.toTemperedDistribution_apply]
     simp [ψ]
   _ = ∫ x, 𝓕 ψ x • f x := by
     rw [← Lp.fourier_toTemperedDistribution_eq,TemperedDistribution.fourier_apply,
       Lp.toTemperedDistribution_apply]
     apply integral_congr_ae
     filter_upwards [hf.coeFn_toLp] with x hx
     rw [hx]
   _ = ∫ x, ψ x • 𝓕 f x := by
     simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
       Real.continuous_fourierChar continuous_inner ψ.integrable hi
   _ = _ := by simp [ψ]
theorem translate_bound {f g : V → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
   (hi : Integrable f) (hj : Integrable g) (v : V) (hs : ∀ x, f x = 0 ∨ f (x+v) = 0)
   (C : ℝ) (hb : ∀ w, ‖(𝐞 (⟪v,w⟫_ℝ) : ℂ) - 1‖ * ‖𝓕 f w‖ ≤ C * ‖𝓕 g w‖) :
   ‖hf.toLp f‖ ≤ C * ‖hg.toLp g‖ := by
 have ht := hf.comp_measurePreserving (measurePreserving_add_right volume v)
 have ht' : Integrable (f ∘ fun x => x+v) := hi.comp_add_right v
 let a := ht.toLp _
 let b := hf.toLp _
 let d := hg.toLp _
 have low : ‖b‖ ≤ ‖a-b‖ := by
   apply Lp.norm_le_norm_of_ae_le
   filter_upwards [Lp.coeFn_sub a b,ht.coeFn_toLp,hf.coeFn_toLp] with x hx hy hz
   change a x = f (x+v) at hy
   change b x = f x at hz
   rw [hx,Pi.sub_apply,hy,hz]
   rcases hs x with he|he <;> simp [he]
 refine low.trans ?_
 change ‖a-b‖ ≤ C * ‖d‖
 rw [← Lp.norm_fourier_eq (a-b),← Lp.norm_fourier_eq d]
 change ‖Lp.fourierTransformₗᵢ V ℂ (a-b)‖ ≤ _
 rw [map_sub]
 change ‖𝓕 a - 𝓕 b‖ ≤ C * ‖𝓕 d‖
 apply Lp.norm_le_mul_norm_of_ae_le_mul
 filter_upwards [Lp.coeFn_sub (𝓕 a) (𝓕 b),fourier_ae ht ht',fourier_ae hf hi,
   fourier_ae hg hj] with w hw ha hb' hd
 have eq : 𝓕 (f ∘ fun x => x+v) w = (𝐞 (⟪v,w⟫_ℝ) : ℂ) * 𝓕 f w :=
   congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ V) f v) w
 rw [hw,Pi.sub_apply,ha,hb',hd,eq,← sub_one_mul,norm_mul]
 exact hb w
end Plancherel

def wave (w x : E n) : ℂ := 𝐞 (-⟪x,w⟫_ℝ)
def freq (v w : E n) : ℂ := -2 * ↑Real.pi * Complex.I * ↑⟪v,w⟫_ℝ
def symbol (j : Fin n) (w : E n) : ℂ :=
 (freq (EuclideanSpace.single j 1) w +
   Complex.I * freq (EuclideanSpace.single j Complex.I) w) / 2
theorem wave_diff (w : E n) : Differentiable ℝ (wave w) :=
 Real.differentiable_fourierChar_neg_bilinear_left (innerSL ℝ) w
theorem wave_deriv (w x v : E n) : fderiv ℝ (wave w) x v = freq v w * wave w x :=
 Real.fderiv_fourierChar_neg_bilinear_left_apply (innerSL ℝ) x v w
theorem wave_ibp (w v : E n) {Ω : Set (E n)} {φ : E n → ℂ}
   (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (ho : tsupport φ ⊆ Ω) :
   (∫ x in Ω, wave w x * fderiv ℝ φ x v) =
     -(freq v w * ∫ x in Ω, wave w x * φ x) := by
 have hw := (wave_diff w).continuous
 have h1 : Integrable (fun x => fderiv ℝ (wave w) x v * φ x) := by
   simp_rw [wave_deriv]
   exact ((continuous_const.mul hw).mul hc.continuous).integrable_of_hasCompactSupport
     (HasCompactSupport.mul_left hs)
 have h2 : Integrable (fun x => wave w x * fderiv ℝ φ x v) :=
   (hw.mul ((hc.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
     (HasCompactSupport.mul_left (hs.fderiv_apply ℝ v))
 have h3 : Integrable (fun x => wave w x * φ x) :=
   (hw.mul hc.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hs)
 rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
       simp [fderiv_of_notMem_tsupport ℝ (mt (@ho x) hx)]),
     setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
       simp [image_eq_zero_of_notMem_tsupport (mt (@ho x) hx)]),
     integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3 (fun x _ => wave_diff w x)
       (fun x _ => hc.differentiable (by simp) x)]
 simp_rw [wave_deriv,mul_assoc (freq v w),integral_const_mul]
theorem wave_dbar (w : E n) (j : Fin n) {Ω : Set (E n)} {φ : E n → ℂ}
   (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (ho : tsupport φ ⊆ Ω) :
   (∫ x in Ω, wave w x * dbarCoeff j φ x) =
     -(symbol j w * ∫ x in Ω, wave w x * φ x) := by
 have hi (v : E n) : Integrable (fun x => wave w x * fderiv ℝ φ x v) (volume.restrict Ω) :=
   ((wave_diff w).continuous.mul
     ((hc.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
     (HasCompactSupport.mul_left (hs.fderiv_apply ℝ v))
 simp only [dbarCoeff,← mul_div_assoc,mul_add,mul_left_comm (wave w _) Complex.I]
 rw [integral_div,integral_add (hi _) ((hi _).const_mul _),integral_const_mul,
   wave_ibp w _ hc hs ho,wave_ibp w _ hc hs ho]
 unfold symbol
 ring

def spike (K : Idx n) (f : E n → ℂ) : Form n := fun J => if J = K then f else 0
theorem spike_sq {Ω : Set (E n)} {K : Idx n} {q : ℕ} (hk : K.card = q)
   {f : E n → ℂ} (hf : MemLp f 2 (volume.restrict Ω)) :
   squareIntegrableForm Ω q (spike K f) := by
 constructor
 · intro J
   unfold spike
   split
   · exact hf
   · exact MemLp.zero
 · intro J hj
   have h : J ≠ K := by rintro rfl; exact hj hk
   simp [spike,h]
theorem spike_pair (Ω : Set (E n)) (K : Idx n) (f : E n → ℂ) (u : Form n) :
   pairing Ω (spike K f) u = ∫ x in Ω, f x * conj (u K x) := by
 rw [pairing,Finset.sum_eq_single K]
 · simp [spike]
 · intro J _ h
   simp [spike,h]
 · simp
def signTop (j : Fin n) : ℂ :=
 (-1 : ℂ) ^ ((Finset.univ : Idx n).filter (fun k => k < j)).card
theorem wave_graph {Ω : Set (E n)} (hb : Bornology.IsBounded Ω) (j : Fin n) (w : E n) :
   dbarGraph Ω (n-1) (spike (Finset.univ.erase j) (wave w))
     (spike Finset.univ (fun x => (signTop j * symbol j w) * wave w x)) := by
 let : IsFiniteMeasure (volume.restrict Ω) := ⟨by
   rw [Measure.restrict_apply_univ]
   exact hb.measure_lt_top⟩
 have hw : MemLp (wave w) 2 (volume.restrict Ω) := by
   refine MemLp.of_bound (wave_diff w).continuous.aestronglyMeasurable 1 ?_
   exact Filter.Eventually.of_forall fun x => by simp [wave,Circle.norm_coe]
 have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.succ_le_of_lt (Fin.pos j))
 refine ⟨spike_sq (by simp [Finset.card_erase_of_mem]) hw,
   spike_sq (by simp [hn]) (hw.const_mul _),?_⟩
 intro J hj φ hc hs ho
 have he : J = Finset.univ := (Finset.card_eq_iff_eq_univ J).mp (by simpa [hn] using hj)
 subst J
 rw [Finset.sum_eq_single j]
 · simp only [spike,ite_true,mul_assoc,integral_const_mul,wave_dbar w j hc hs ho]
   unfold signTop
   ring
 · intro k hk hkj
   have hne := mt (Finset.erase_inj Finset.univ hk).mp hkj
   simp [spike,hne]
 · simp
def conjugateExt (Ω : Set (E n)) (f : E n → ℂ) : E n → ℂ :=
 Ω.indicator (fun x => conj (f x))
theorem fourier_ext {Ω : Set (E n)} (hm : MeasurableSet Ω) (f : E n → ℂ) (w : E n) :
   𝓕 (conjugateExt Ω f) w = ∫ x in Ω, wave w x * conj (f x) := by
 rw [Real.fourier_eq,← integral_indicator hm]
 apply integral_congr_ae
 refine Filter.Eventually.of_forall fun x => ?_
 by_cases hx : x ∈ Ω <;> simp [conjugateExt,hx,wave,Circle.smul_def]
theorem top_fourier {Ω : Set (E n)} (hm : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
   {u a : Form n} (ha : adjointGraph Ω n u a) (j : Fin n) (w : E n) :
   ‖𝓕 (conjugateExt Ω (a (Finset.univ.erase j))) w‖ =
     ‖symbol j w‖ * ‖𝓕 (conjugateExt Ω (u Finset.univ)) w‖ := by
 have he := ha.2.2 _ _ (wave_graph hb j w)
 rw [spike_pair,spike_pair] at he
 simp only [mul_assoc,integral_const_mul] at he
 rw [fourier_ext hm,fourier_ext hm,← he]
 simp [signTop]
theorem phase_bound (t : ℝ) (j : Fin n) (w : E n) :
   ‖(𝐞 (⟪t • EuclideanSpace.single j (1 : ℂ),w⟫_ℝ) : ℂ) - 1‖ ≤
     (2 * ‖t‖) * ‖symbol j w‖ := by
 let v : E n := EuclideanSpace.single j 1
 have he : (symbol j w).im = -Real.pi * ⟪v,w⟫_ℝ := by
   simp [symbol,freq,Complex.div_ofNat_im,v]
   ring
 have him := Complex.abs_im_le_norm (symbol j w)
 rw [he,abs_mul,abs_neg,abs_of_pos Real.pi_pos] at him
 change ‖(𝐞 (⟪t • v,w⟫_ℝ) : ℂ) - 1‖ ≤ _
 rw [real_inner_smul_left,Real.fourierChar_apply,mul_comm _ Complex.I]
 refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
 rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos zero_lt_two]
 calc
   _ = 2 * ‖t‖ * (Real.pi * |⟪v,w⟫_ℝ|) := by rw [Real.norm_eq_abs]; ring
   _ ≤ _ := mul_le_mul_of_nonneg_left him (by positivity)

theorem ext_mem {Ω : Set (E n)} (hm : MeasurableSet Ω)
   {f : E n → ℂ} (hf : MemLp f 2 (volume.restrict Ω)) :
   MemLp (conjugateExt Ω f) 2 volume := (memLp_indicator_iff_restrict hm).mpr hf.star
theorem ext_int {Ω : Set (E n)} (hm : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
   {f : E n → ℂ} (hf : MemLp f 2 (volume.restrict Ω)) :
   Integrable (conjugateExt Ω f) := by
 let : IsFiniteMeasure (volume.restrict Ω) := ⟨by
   rw [Measure.restrict_apply_univ]
   exact hb.measure_lt_top⟩
 exact (integrable_indicator_iff hm).mpr (hf.star.integrable (by norm_num))
theorem ext_norm {Ω : Set (E n)} (hm : MeasurableSet Ω) {x : ScalarL2 Ω}
   {f : E n → ℂ} (hf : MemLp f 2 (volume.restrict Ω)) (hx : x =ᵐ[volume.restrict Ω] f) :
   ‖(ext_mem hm hf).toLp _‖ = ‖x‖ := by
 rw [Lp.norm_toLp,Lp.norm_def,eLpNorm_congr_ae hx,conjugateExt,
   eLpNorm_indicator_eq_eLpNorm_restrict hm]
 exact congrArg ENNReal.toReal (eLpNorm_star (f := f))
theorem top_coeff {Ω : Set (E n)} (hm : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
   (j : Fin n) (t : ℝ) (hs : ∀ x ∈ Ω, x + t • EuclideanSpace.single j (1 : ℂ) ∉ Ω)
   {u a : Form n} (ha : adjointGraph Ω n u a) :
   ‖pack Ω u Finset.univ‖ ≤ 2 * ‖t‖ * ‖pack Ω a (Finset.univ.erase j)‖ := by
 have hu := ha.1.1 Finset.univ
 have hv := ha.2.1.1 (Finset.univ.erase j)
 rw [← ext_norm hm hu (rep_pack ha.1 _),← ext_norm hm hv (rep_pack ha.2.1 _)]
 apply translate_bound (ext_mem hm hu) (ext_mem hm hv) (ext_int hm hb hu) (ext_int hm hb hv)
   (t • EuclideanSpace.single j (1 : ℂ))
 · intro x
   by_cases h : x ∈ Ω
   · exact Or.inr (indicator_of_notMem (hs x h) _)
   · exact Or.inl (indicator_of_notMem h _)
 · intro w
   rw [top_fourier hm hb ha,← mul_assoc]
   exact mul_le_mul_of_nonneg_right (phase_bound t j w) (norm_nonneg _)
theorem top_norm {Ω : Set (E n)} {x : H Ω} (hx : Degree n x) :
   ‖x‖ ^ 2 = ‖x Finset.univ‖ ^ 2 := by
 rw [PiLp.norm_sq_eq_of_L2,Finset.sum_eq_single Finset.univ]
 · intro J _ h
   have hj : J.card ≠ n := fun he => h ((Finset.card_eq_iff_eq_univ J).mp (by simpa using he))
   rw [hx J hj,norm_zero,zero_pow (by decide : 2 ≠ 0)]
 · simp
theorem pairing_norm {Ω : Set (E n)} {q : ℕ} {u : Form n} (hu : squareIntegrableForm Ω q u) :
   (pairing Ω u u).re = ‖pack Ω u‖ ^ 2 := by
 rw [(rep_pack hu).pair (rep_pack hu),inner_self_eq_norm_sq_to_K,
   RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re]
theorem top_estimate (hn : 1 ≤ n) {Ω : Set (E n)} (hm : MeasurableSet Ω)
   (hb : Bornology.IsBounded Ω) : BasicEstimate Ω n := by
 let j : Fin n := ⟨0,hn⟩
 obtain ⟨R,hR⟩ := hb.exists_norm_le
 let t := 2 * R + 1
 have hs : ∀ x ∈ Ω, x + t • EuclideanSpace.single j (1 : ℂ) ∉ Ω := by
   intro x hx hy
   have h := norm_sub_le (x + t • EuclideanSpace.single j (1 : ℂ)) x
   rw [add_sub_cancel_left,norm_smul,PiLp.norm_single,norm_one,mul_one,
     Real.norm_eq_abs] at h
   have ht := (le_abs_self t).trans h
   unfold t at ht
   linarith [hR _ hy,hR x hx]
 refine ⟨(2 * ‖t‖)^2,sq_nonneg _,?_⟩
 intro u d a hd ha
 rw [pairing_norm hd.1,pairing_norm hd.2.1,pairing_norm ha.2.1,
   top_norm (((rep_pack hd.1).degree n).mp hd.1)]
 refine (pow_le_pow_left₀ (norm_nonneg _) (top_coeff hm hb j t hs ha) 2).trans ?_
 rw [mul_pow]
 apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
 exact (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (pack Ω a) _) 2).trans
   (le_add_of_nonneg_left (sq_nonneg _))
theorem top_solution (hn : 1 ≤ n) {Ω : Set (E n)} (hm : MeasurableSet Ω)
   (hb : Bornology.IsBounded Ω) : Result Ω n :=
 of_estimate hm (top_estimate hn hm hb)

theorem from_middle_estimate
   (mid : ∀ (n : ℕ), 1 ≤ n → ∀ Ω : Set (E n), IsOpen Ω → IsConnected Ω →
     Bornology.IsBounded Ω → pseudoconvex Ω → ∀ q : ℕ, 1 ≤ q → q < n → BasicEstimate Ω q) :
   OMA.R_arxiv_2504_03562_R1_H2_R2.H1 := by
 intro n hn Ω ho hc hb hp q hq hqn
 rcases hqn.eq_or_lt with rfl | hl
 · exact top_solution hn ho.measurableSet hb
 · exact of_estimate ho.measurableSet (mid n hn Ω ho hc hb hp q hq hl)

section Coordinate
variable {Ω : Set (E n)} {R : ℝ}
def bar (j : Fin n) : E n →L[ℝ] ℂ :=
 Complex.conjCLE.toContinuousLinearMap.comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n => ℂ) j)
theorem bar_apply (j : Fin n) (x : E n) : bar j x = conj (x j) := rfl
theorem bar_rule (j k : Fin n) {φ : E n → ℂ} (hc : ContDiff ℝ ∞ φ) (x : E n) :
   dbarCoeff k (⇑(bar j) * φ) x =
     bar j x * dbarCoeff k φ x + if k = j then φ x else 0 := by
 unfold dbarCoeff
 rw [fderiv_mul (bar j |>.differentiableAt) (hc.differentiable (by simp) x),
   (bar j).fderiv]
 by_cases h : k = j
 · subst k
   simp [bar_apply]
   ring_nf
   simp [Complex.I_sq]
   ring
 · simp [bar_apply,h,Ne.symm h]
   ring
def Radius (Ω : Set (E n)) (R : ℝ) : Prop :=
 0 ≤ R ∧ ∀ᵐ x ∂volume.restrict Ω, ‖x‖ ≤ R
theorem radius_exists (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) : ∃ R, Radius Ω R := by
 obtain ⟨R,hR⟩ := hb.exists_norm_le
 refine ⟨max R 0,le_max_right _ _,?_⟩
 filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
 exact (hR x hx).trans (le_max_left _ _)
theorem Radius.bound (h : Radius Ω R) (j : Fin n) (f : ScalarL2 Ω) :
   ∀ᵐ x ∂volume.restrict Ω, ‖bar j x * f x‖ ≤ R * ‖f x‖ := by
 filter_upwards [h.2] with x hx
 rw [norm_mul,bar_apply,RCLike.norm_conj]
 exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le x j).trans hx) (norm_nonneg _)
theorem Radius.mem (h : Radius Ω R) (j : Fin n) (f : ScalarL2 Ω) :
   MemLp (fun x => bar j x * f x) 2 (volume.restrict Ω) :=
 (Lp.memLp f).of_le_mul ((bar j).continuous.aestronglyMeasurable.mul
   (Lp.memLp f).aestronglyMeasurable) (h.bound j f)
def mult (h : Radius Ω R) (j : Fin n) (u : H Ω) : H Ω :=
 WithLp.toLp 2 fun J => (h.mem j (u J)).toLp _
theorem mult_ae (h : Radius Ω R) (j : Fin n) (u : H Ω) (J : Idx n) :
   mult h j u J =ᵐ[volume.restrict Ω] fun x => bar j x * u J x :=
 (h.mem j (u J)).coeFn_toLp
theorem mult_bound (h : Radius Ω R) (j : Fin n) (u : H Ω) : ‖mult h j u‖ ≤ R * ‖u‖ := by
 apply le_of_sq_le_sq _ (mul_nonneg h.1 (norm_nonneg _))
 rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
 refine Finset.sum_le_sum fun J _ => ?_
 rw [← mul_pow]
 apply pow_le_pow_left₀ (norm_nonneg _)
 apply Lp.norm_le_mul_norm_of_ae_le_mul
 filter_upwards [mult_ae h j u J,h.bound j (u J)] with x he hx
 rw [he]
 exact hx
theorem Degree.mult {u : H Ω} {q : ℕ} (hu : Degree q u) (h : Radius Ω R) (j : Fin n) :
   Degree q (mult h j u) := by
 intro J hj
 apply Lp.ext
 have he := mult_ae h j u J
 rw [hu J hj] at he
 filter_upwards [he,Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx hz
 rw [hx,hz,Pi.zero_apply,mul_zero]
theorem test_mult (h : Radius Ω R) (j : Fin n) (u : H Ω) (J : Idx n)
   {φ : E n → ℂ} (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
   test Ω φ (mult h j u J) = test Ω (⇑(bar j) * φ) (u J) := by
 rw [test_apply (hc.continuous.memLp_of_hasCompactSupport hs) (mult_ae h j u J),
   test_apply (((bar j).continuous.mul hc.continuous).memLp_of_hasCompactSupport
     (HasCompactSupport.mul_left hs)) Filter.EventuallyEq.rfl]
 simp only [Pi.mul_apply,mul_assoc,mul_left_comm]
theorem test_product (h : Radius Ω R) (j k : Fin n) (u : H Ω) (K : Idx n)
   {φ : E n → ℂ} (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
   test Ω (dbarCoeff k (⇑(bar j) * φ)) (u K) =
     test Ω (dbarCoeff k φ) (mult h j u K) + if k = j then test Ω φ (u K) else 0 := by
 have hφ : MemLp φ 2 (volume.restrict Ω) := hc.continuous.memLp_of_hasCompactSupport hs
 have hd := test_deriv Ω hc hs k
 rw [test_apply (test_deriv Ω (φ := ⇑(bar j) * φ) ((bar j).contDiff.mul hc) (HasCompactSupport.mul_left hs) k)
     Filter.EventuallyEq.rfl,test_apply hd (mult_ae h j u K),test_apply hφ Filter.EventuallyEq.rfl]
 simp_rw [bar_rule j k hc]
 by_cases he : k = j
 · simp only [if_pos he,mul_add]
   have hi : Integrable (fun z => u K z * φ z) (volume.restrict Ω) :=
     (Lp.memLp (u K)).integrable_mul hφ
   rw [integral_add _ hi]
   · simp only [mul_assoc,mul_left_comm]
   · have hmul : Integrable (fun z => bar j z * u K z * dbarCoeff k φ z) (volume.restrict Ω) :=
       (h.mem j (u K)).integrable_mul hd
     simpa only [mul_assoc,mul_left_comm] using hmul
 · simp only [if_neg he,add_zero,mul_assoc,mul_left_comm]

def axis (J : Idx n) (x : ScalarL2 Ω) : H Ω := PiLp.single 2 J x
theorem axis_apply (J K : Idx n) (x : ScalarL2 Ω) :
   axis J x K = if K = J then x else 0 := by
 simp [axis,PiLp.single_apply]
theorem norm_axis (J : Idx n) (x : ScalarL2 Ω) : ‖axis J x‖ = ‖x‖ :=
 PiLp.norm_single 2 (fun _ : Idx n => ScalarL2 Ω) J x
theorem axis_inner (J : Idx n) (u : H Ω) : ⟪axis J (u J),u⟫_ℂ = ↑‖u J‖ ^ 2 := by
 rw [PiLp.inner_apply,Finset.sum_eq_single J]
 · rw [axis_apply,if_pos rfl,inner_self_eq_norm_sq_to_K]
   rfl
 · intro K _ hk
   rw [axis_apply,if_neg hk,inner_zero_left]
 · simp
def orderSign (L : Idx n) (k : Fin n) : ℂ := (-1 : ℂ) ^ (L.filter (fun i => i < k)).card
theorem rhs_sum (L : Idx n) (φ : E n → ℂ) (u : H Ω) :
   rhs Ω L φ u = -(∑ k ∈ L, orderSign L k *
     test Ω (dbarCoeff k φ) (u (L.erase k))) := by
 simp only [rhs,neg_apply,sum_apply,smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
 rfl
theorem rhs_bar (h : Radius Ω R) (j : Fin n) (L : Idx n) (u : H Ω)
   {φ : E n → ℂ} (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
   rhs Ω L (⇑(bar j) * φ) u = rhs Ω L φ (mult h j u) -
     if j ∈ L then orderSign L j * test Ω φ (u (L.erase j)) else 0 := by
 rw [rhs_sum,rhs_sum]
 simp_rw [test_product h j _ u _ hc hs,mul_add,Finset.sum_add_distrib]
 simp only [mul_ite,mul_zero,Finset.sum_ite_eq',neg_add,sub_eq_add_neg]
theorem multiply_axis (h : Radius Ω R) {j : Fin n} {J : Idx n} (hj : j ∈ J)
   {q : ℕ} (hq : J.card = q+1) {f : ScalarL2 Ω} {g : H Ω}
   (hd : Maximal q (axis (J.erase j) f) g) :
   Maximal q (mult h j (axis (J.erase j) f))
     (mult h j g + orderSign J j • axis J f) := by
 refine ⟨hd.1.mult h j,?_,?_⟩
 · intro L hl
   have ne : L ≠ J := fun e => hl (e ▸ hq)
   change mult h j g L + orderSign J j • axis J f L = 0
   rw [hd.2.1.mult h j L hl,axis_apply,if_neg ne,smul_zero,add_zero]
 · intro L hl φ hc hs ho
   have he := hd.2.2 L hl (⇑(bar j) * φ) ((bar j).contDiff.mul hc)
     (HasCompactSupport.mul_left hs) (tsupport_mul_subset_right.trans ho)
   rw [← test_mult h j g L hc hs,rhs_bar h j L _ hc hs] at he
   change test Ω φ (mult h j g L + orderSign J j • axis J f L) = _
   rw [map_add,map_smul,smul_eq_mul,he,axis_apply J L]
   by_cases e : L = J
   · subst L
     rw [if_pos hj,axis_apply,if_pos rfl,if_pos rfl,sub_add_cancel]
   · rw [if_neg e,map_zero,mul_zero,add_zero]
     by_cases hl' : j ∈ L
     · have hk : L.erase j ≠ J.erase j := by
         intro heq
         exact e ((Finset.insert_erase hl').symm.trans
           ((congrArg (insert j) heq).trans (Finset.insert_erase hj)))
       rw [if_pos hl',axis_apply,if_neg hk,map_zero,mul_zero,sub_zero]
     · rw [if_neg hl',sub_zero]
theorem Adjoint.test {q : ℕ} {u a v w : H Ω} (ha : Adjoint q u a)
   (hd : Maximal (q-1) v w) : ⟪w,u⟫_ℂ = ⟪v,a⟫_ℂ := by
 have ha' := ((rep_raw u).adjoint (rep_raw a) q).mpr ha
 have hd' := ((rep_raw v).maximal (rep_raw w) (q-1)).mpr hd
 have e := ha'.2.2 _ _ hd'
 rw [(rep_raw w).pair (rep_raw u),(rep_raw v).pair (rep_raw a)] at e
 rw [← inner_conj_symm w u,← inner_conj_symm v a,e]

theorem coefficient_bound (h : Radius Ω R) {q : ℕ} (hq : 1 ≤ q)
   {u a g : H Ω} (ha : Adjoint q u a) {J : Idx n} (hJ : J.card = q)
   {j : Fin n} (hj : j ∈ J) (hd : Maximal (q-1) (axis (J.erase j) (u J)) g) :
   ‖u J‖ ^ 2 ≤ R * ‖u J‖ * ‖a‖ + R * ‖g‖ * ‖u‖ := by
 have he := ha.test (multiply_axis h hj (hJ.trans (Nat.sub_add_cancel hq).symm) hd)
 rw [inner_add_left,inner_smul_left,axis_inner] at he
 have he' := congrArg norm (eq_sub_of_add_eq' he)
 simp only [norm_mul,RCLike.norm_conj,orderSign,norm_pow,norm_neg,norm_one,one_pow,
   one_mul,Complex.norm_real,Real.norm_eq_abs,abs_norm] at he'
 rw [he']
 refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
 · refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
   exact (mult_bound h j _).trans (by rw [norm_axis])
 · exact (norm_inner_le_norm _ _).trans
     (mul_le_mul_of_nonneg_right (mult_bound h j g) (norm_nonneg _))
def Controlled (q : ℕ) (z : Triple Ω) : Prop :=
 ∀ J : Idx n, J.card = q → ∃ j ∈ J, ∃ g : H Ω,
   Maximal (q-1) (axis (J.erase j) (z.1 J)) g ∧ ‖g‖ ≤ ‖z.2‖
def DenseCore (Ω : Set (E n)) (q : ℕ) : Prop :=
 Dense {z : graph Ω q | Controlled q z.val}
theorem core_bound (h : Radius Ω R) {q : ℕ} (hq : 1 ≤ q)
   {z : Triple Ω} (hz : Joint Ω q z) (hc : Controlled q z) :
   ‖z.1‖ ≤ (Fintype.card (Idx n) : ℝ) * (2 * R) * ‖z.2‖ := by
 have hR := h.1
 have step (J : Idx n) : ‖z.1 J‖ ^ 2 ≤ (2 * R * ‖z.2‖) * ‖z.1‖ := by
   by_cases hJ : J.card = q
   · obtain ⟨j,hj,g,hd,hg⟩ := hc J hJ
     have ha : ‖z.2.ofLp.2‖ ≤ ‖z.2‖ := by
       apply le_of_sq_le_sq _ (norm_nonneg _)
       rw [WithLp.prod_norm_sq_eq_of_L2]
       exact le_add_of_nonneg_left (sq_nonneg _)
     refine (coefficient_bound h hq hz.2 hJ hj hd).trans ?_
     calc
       _ ≤ R * ‖z.1‖ * ‖z.2‖ + R * ‖z.2‖ * ‖z.1‖ := by
         have hu := PiLp.norm_apply_le z.1 J
         gcongr
       _ = _ := by ring
   · rw [hz.1.1 J hJ,norm_zero,zero_pow (by decide : 2 ≠ 0)]
     positivity
 rcases (norm_nonneg z.1).eq_or_lt with he|hp
 · rw [← he]
   positivity
 apply (mul_le_mul_iff_left₀ hp).mp
 rw [← sq,PiLp.norm_sq_eq_of_L2]
 refine (Finset.sum_le_sum (s := Finset.univ) (fun J _ => step J)).trans ?_
 rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
 exact le_of_eq (by ring)
theorem of_dense_core {q : ℕ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hq : 1 ≤ q)
   (hc : DenseCore Ω q) : Result Ω q := by
 obtain ⟨R,hR⟩ := radius_exists ho hb
 let C := (Fintype.card (Idx n) : ℝ) * (2 * R)
 have hc' : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two hR.1)
 have he (z : graph Ω q) : ‖z.val.1‖ ≤ C * ‖z.val.2‖ := by
   apply closure_minimal (s := {z : graph Ω q | Controlled q z.val})
     (t := {z : graph Ω q | ‖z.val.1‖ ≤ C * ‖z.val.2‖}) ?_ ?_ (hc z)
   · exact fun y hy => core_bound hR hq y.property hy
   · exact isClosed_le (by fun_prop) (by fun_prop)
 have bound : ∃ C : ℝ≥0, ∀ z ∈ graph Ω q, ‖z.1‖ ≤ C * ‖z.2‖ :=
   ⟨⟨C,hc'⟩,fun z hz => he ⟨z,hz⟩⟩
 exact of_graph_bound ho.measurableSet bound

def Grad (f : ScalarL2 Ω) (d : Fin n → ScalarL2 Ω) : Prop :=
 ∀ k : Fin n, ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
   test Ω φ (d k) = -test Ω (dbarCoeff k φ) f
def wedge (K : Idx n) (d : Fin n → ScalarL2 Ω) : H Ω :=
 WithLp.toLp 2 fun L : Idx n => ∑ k ∈ L,
   if L.erase k = K then orderSign L k • d k else 0
theorem wedge_row (K L : Idx n) (d : Fin n → ScalarL2 Ω) :
   ‖wedge K d L‖ ^ 2 ≤ ∑ k : Fin n, if L = insert k K then ‖d k‖ ^ 2 else 0 := by
 by_cases h : ∃ k ∈ L, L.erase k = K
 · obtain ⟨k,hk,rfl⟩ := h
   have he : wedge (L.erase k) d L = orderSign L k • d k := by
     unfold wedge
     rw [WithLp.ofLp_toLp,Finset.sum_eq_single k]
     · simp
     · intro i hi hne
       exact if_neg (mt (Finset.erase_inj L hi).mp hne)
     · exact fun hn => (hn hk).elim
   rw [he,norm_smul]
   refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
     if L = insert i (L.erase k) then ‖d i‖ ^ 2 else (0 : ℝ))
     (fun i _ => by split <;> positivity) (Finset.mem_univ k))
   simp [Finset.insert_erase hk,orderSign]
 · have he : wedge K d L = 0 := by
     exact Finset.sum_eq_zero fun k hk => if_neg (fun e => h ⟨k,hk,e⟩)
   rw [he,norm_zero,zero_pow (by decide : 2 ≠ 0)]
   exact Finset.sum_nonneg fun i _ => by split <;> positivity
theorem wedge_bound (K : Idx n) (d : Fin n → ScalarL2 Ω) :
   ‖wedge K d‖ ^ 2 ≤ ∑ k, ‖d k‖ ^ 2 := by
 rw [PiLp.norm_sq_eq_of_L2]
 refine (Finset.sum_le_sum (s := Finset.univ) fun L _ => wedge_row K L d).trans ?_
 rw [Finset.sum_comm]
 simp
theorem Grad.maximal {d : Fin n → ScalarL2 Ω} {f : ScalarL2 Ω} (h : Grad f d)
   (K : Idx n) : Maximal K.card (axis K f) (wedge K d) := by
 refine ⟨fun L hl => ?_,fun L hl => ?_,?_⟩
 · exact (axis_apply K L f).trans (if_neg (fun he => hl (congrArg Finset.card he)))
 · unfold wedge
   rw [WithLp.ofLp_toLp]
   apply Finset.sum_eq_zero
   intro k hk
   refine if_neg fun he => hl ?_
   rw [← he,Finset.card_erase_of_mem hk,Nat.sub_add_cancel (Finset.card_pos.mpr ⟨k,hk⟩)]
 · intro L _ φ hc hs ho
   rw [rhs_sum,wedge,WithLp.ofLp_toLp,map_sum,← Finset.sum_neg_distrib]
   refine Finset.sum_congr rfl fun k _ => ?_
   rw [axis_apply]
   by_cases he : L.erase k = K
   · rw [if_pos he,if_pos he,map_smul,smul_eq_mul,h k φ hc hs ho,mul_neg]
   · rw [if_neg he,if_neg he,map_zero,map_zero,mul_zero,neg_zero]
def Morrey (q : ℕ) (z : Triple Ω) : Prop :=
 ∀ J : Idx n, J.card = q → ∃ d : Fin n → ScalarL2 Ω,
   Grad (z.1 J) d ∧ ∑ k, ‖d k‖ ^ 2 ≤ ‖z.2‖ ^ 2
theorem Morrey.controlled {q : ℕ} (hq : 1 ≤ q) {z : Triple Ω} (h : Morrey q z) :
   Controlled q z := by
 intro J hJ
 obtain ⟨j,hj⟩ := Finset.card_pos.mp (hJ.symm ▸ hq : 0 < J.card)
 obtain ⟨d,hd,hb⟩ := h J hJ
 refine ⟨j,hj,wedge (J.erase j) d,?_,le_of_sq_le_sq ((wedge_bound _ _).trans hb) (norm_nonneg _)⟩
 simpa only [Finset.card_erase_of_mem hj,hJ] using hd.maximal (J.erase j)

theorem smooth_ibp {𝕜 : Type} [RCLike 𝕜] {f φ : E n → 𝕜} (hf : ContDiff ℝ ∞ f)
   (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (ho : tsupport φ ⊆ Ω) (v : E n) :
   (∫ x in Ω, f x * fderiv ℝ φ x v) = -(∫ x in Ω, fderiv ℝ f x v * φ x) := by
 have h1 : Integrable (fun x => fderiv ℝ f x v * φ x) :=
   (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul
     hc.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hs)
 have h2 : Integrable (fun x => f x * fderiv ℝ φ x v) :=
   (hf.continuous.mul ((hc.continuous_fderiv (by simp)).clm_apply
     continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.mul_left (hs.fderiv_apply ℝ v))
 have h3 : Integrable (fun x => f x * φ x) :=
   (hf.continuous.mul hc.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hs)
 rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
       simp [fderiv_of_notMem_tsupport ℝ (mt (@ho x) hx)]),
     setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
       simp [image_eq_zero_of_notMem_tsupport (mt (@ho x) hx)])]
 exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
   (fun x _ => hf.differentiable (by simp) x) (fun x _ => hc.differentiable (by simp) x)
theorem smooth_grad {f : E n → ℂ} {b : ScalarL2 Ω} (hf : ContDiff ℝ ∞ f)
   (hs : HasCompactSupport f) (he : b =ᵐ[volume.restrict Ω] f) :
   Grad b (fun k => (test_deriv Ω hf hs k).toLp _) := by
 intro k φ hc ht ho
 have hφ : MemLp φ 2 (volume.restrict Ω) := hc.continuous.memLp_of_hasCompactSupport ht
 rw [test_apply hφ (test_deriv Ω hf hs k).coeFn_toLp,test_apply (test_deriv Ω hc ht k) he]
 have hi (v : E n) : Integrable (fun x => f x * fderiv ℝ φ x v) (volume.restrict Ω) :=
   (hf.continuous.mul ((hc.continuous_fderiv (by simp)).clm_apply
     continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.mul_left (ht.fderiv_apply ℝ v))
 have hj (v : E n) : Integrable (fun x => fderiv ℝ f x v * φ x) (volume.restrict Ω) :=
   (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul
     hc.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_left ht)
 simp only [dbarCoeff,← mul_div_assoc,div_mul_eq_mul_div,mul_add,add_mul,
   mul_left_comm (f _) Complex.I,mul_assoc Complex.I]
 rw [integral_div,integral_div,integral_add (hj _) ((hj _).const_mul _),
   integral_add (hi _) ((hi _).const_mul _),integral_const_mul,integral_const_mul,
   smooth_ibp hf hc ht ho,smooth_ibp hf hc ht ho]
 ring
def Smooth (u : Form n) : Prop :=
 ∀ J, ContDiff ℝ ∞ (u J) ∧ HasCompactSupport (u J)
def SmoothDensity (Ω : Set (E n)) (q : ℕ) : Prop :=
 Dense {z : graph Ω q | ∃ u : Form n, Rep z.val.1 u ∧ Smooth u}
def SmoothMorrey (Ω : Set (E n)) (q : ℕ) : Prop :=
 ∀ z : graph Ω q, ∀ u : Form n, Rep z.val.1 u → Smooth u →
   ∀ J : Idx n, J.card = q →
     (∑ k, (eLpNorm (dbarCoeff k (u J)) 2 (volume.restrict Ω)).toReal ^ 2) ≤ ‖z.val.2‖ ^ 2
theorem dense_core_of_smooth {q : ℕ} (hq : 1 ≤ q) (hd : SmoothDensity Ω q)
   (hm : SmoothMorrey Ω q) : DenseCore Ω q := by
 apply Dense.mono _ hd
 rintro z ⟨u,hu,hs⟩
 apply Morrey.controlled hq
 intro J hJ
 refine ⟨_,smooth_grad (hs J).1 (hs J).2 (hu J),?_⟩
 simp only [Lp.norm_toLp]
 exact hm z u hu hs J hJ

theorem from_boundary_lemmas
   (density : ∀ (n : ℕ), 1 ≤ n → ∀ Ω : Set (E n), IsOpen Ω → IsConnected Ω →
     Bornology.IsBounded Ω → pseudoconvex Ω → ∀ q : ℕ, 1 ≤ q → q < n → SmoothDensity Ω q)
   (morrey : ∀ (n : ℕ), 1 ≤ n → ∀ Ω : Set (E n), IsOpen Ω → IsConnected Ω →
     Bornology.IsBounded Ω → pseudoconvex Ω → ∀ q : ℕ, 1 ≤ q → q < n → SmoothMorrey Ω q) :
   OMA.R_arxiv_2504_03562_R1_H2_R2.H1 := by
 intro n hn Ω ho hc hb hp q hq hqn
 rcases hqn.eq_or_lt with rfl | hl
 · exact top_solution hn ho.measurableSet hb
 · exact of_dense_core ho hb hq (dense_core_of_smooth hq
     (density n hn Ω ho hc hb hp q hq hl) (morrey n hn Ω ho hc hb hp q hq hl))

theorem test_separates (ho : IsOpen Ω) {x : ScalarL2 Ω}
   (h : ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
     test Ω φ x = 0) : x = 0 := by
 rw [Lp.eq_zero_iff_ae_eq_zero]
 apply (ae_restrict_iff' ho.measurableSet).mpr
 apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
   (locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp x).locallyIntegrable (by norm_num)))
 intro g hc hs hg
 have hc' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
 have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
 have he := h _ hc' hs' ((tsupport_comp_subset (g := Complex.ofRealCLM) rfl _).trans hg)
 rw [test_apply (hc'.continuous.memLp_of_hasCompactSupport hs') Filter.EventuallyEq.rfl] at he
 rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
   (fun z hz => by rw [image_eq_zero_of_notMem_tsupport (mt (@hg z) hz),zero_smul])]
 simpa only [Function.comp_apply,Complex.ofRealCLM_apply,Complex.real_smul,mul_comm] using he
theorem Maximal.unique (ho : IsOpen Ω) {q : ℕ} {u d e : H Ω} (hd : Maximal q u d)
   (he : Maximal q u e) : d = e := by
 apply PiLp.ext
 intro J
 by_cases hj : J.card = q+1
 · apply sub_eq_zero.mp
   apply test_separates ho
   intro φ hc hs hφ
   rw [map_sub,hd.2.2 J hj φ hc hs hφ,he.2.2 J hj φ hc hs hφ,sub_self]
 · rw [hd.2.1 J hj,he.2.1 J hj]
theorem test_axis (K : Idx n) (u : H Ω) {φ : E n → ℂ}
   (hφ : MemLp φ 2 (volume.restrict Ω)) :
   test Ω φ (u K) = ⟪axis K (hφ.star.toLp _),u⟫_ℂ := by
 rw [PiLp.inner_apply,Finset.sum_eq_single K]
 · rw [axis_apply,if_pos rfl,test,dif_pos hφ,innerSL_apply_apply]
 · intro J _ hj
   rw [axis_apply,if_neg hj,inner_zero_left]
 · simp
theorem Adjoint.unique (ho : IsOpen Ω) {q : ℕ} {u a b : H Ω} (ha : Adjoint q u a)
   (hb : Adjoint q u b) : a = b := by
 apply PiLp.ext
 intro K
 by_cases hk : K.card = q-1
 · apply sub_eq_zero.mp
   apply test_separates ho
   intro φ hc hs _
   have hφ : MemLp φ 2 (volume.restrict Ω) := hc.continuous.memLp_of_hasCompactSupport hs
   have hc' : ContDiff ℝ ∞ (star φ) :=
     Complex.conjCLE.contDiff.comp hc
   have hs' : HasCompactSupport (star φ) := hs.comp_left (g := ⇑Complex.conjCLE) (map_zero _)
   have hd := (smooth_grad hc' hs' hφ.star.coeFn_toLp).maximal K
   rw [hk] at hd
   rw [map_sub,test_axis K a hφ,test_axis K b hφ,← ha.test hd,← hb.test hd,sub_self]
 · rw [ha.2.1 K hk,hb.2.1 K hk]
theorem graph_injective (ho : IsOpen Ω) (q : ℕ) :
   Function.Injective (fun z : graph Ω q => z.val.1) := by
 rintro ⟨⟨u,d⟩,hd⟩ ⟨⟨v,e⟩,he⟩ huv
 change u = v at huv
 subst v
 change Maximal q u d.ofLp.1 ∧ Adjoint q u d.ofLp.2 at hd
 change Maximal q u e.ofLp.1 ∧ Adjoint q u e.ofLp.2 at he
 have h : d.ofLp = e.ofLp :=
   Prod.ext (hd.1.unique ho he.1) (hd.2.unique ho he.2)
 exact Subtype.ext (Prod.ext rfl (congrArg (WithLp.toLp 2) h))

theorem levi_norm_sq (z v : E n) : levi (fun x => ‖x‖ ^ 2) z v = 4 * ‖v‖ ^ 2 := by
 have line (y : E n) :
     fderiv ℝ (fun w : E n => fderiv ℝ (fun x : E n => ‖x‖ ^ 2) w y) z y = 2 * ‖y‖ ^ 2 := by
   have e : (fun w : E n => fderiv ℝ (fun x : E n => ‖x‖ ^ 2) w y) =
       ⇑(2 • innerSL ℝ y : E n →L[ℝ] ℝ) := by
     funext w
     simp only [fderiv_norm_sq_apply,smul_apply,innerSL_apply_apply,real_inner_comm y]
   rw [e,ContinuousLinearMap.fderiv,smul_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq]
   simp [two_smul,two_mul]
 rw [levi,line,line,norm_smul,Complex.norm_I,one_mul]
 ring
theorem bounded_weight (hb : Bornology.IsBounded Ω) :
   ∃ c : ℝ, 0 < c ∧ ∀ z ∈ Ω, c ≤ Real.exp (-(‖z‖ ^ 2)) ∧ Real.exp (-(‖z‖ ^ 2)) ≤ 1 := by
 obtain ⟨B,hB⟩ := hb.exists_norm_le
 refine ⟨Real.exp (-(B^2)),Real.exp_pos _,fun z hz => ⟨?_,?_⟩⟩
 · exact Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ (norm_nonneg _) (hB z hz) 2))
 · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

def formDomain (Ω : Set (E n)) (q : ℕ) : Submodule ℂ (WithLp 2 (Triple Ω)) :=
 (graph Ω q).comap
   (WithLp.prodContinuousLinearEquiv 2 ℂ (H Ω) (Energy Ω)).toLinearEquiv.toLinearMap
theorem formDomain_complete (Ω : Set (E n)) (q : ℕ) : CompleteSpace (formDomain Ω q) := by
 have hc : IsClosed (formDomain Ω q : Set (WithLp 2 (Triple Ω))) :=
   (joint_closed Ω q).closed.preimage
     (WithLp.prodContinuousLinearEquiv 2 ℂ (H Ω) (Energy Ω)).continuous
 exact hc.completeSpace_coe
theorem formDomain_norm {q : ℕ} (z : formDomain Ω q) :
   ‖z‖ ^ 2 = ‖z.val.ofLp.1‖ ^ 2 + (‖z.val.ofLp.2.ofLp.1‖ ^ 2 + ‖z.val.ofLp.2.ofLp.2‖ ^ 2) := by
 change ‖z.val‖ ^ 2 = _
 rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
 rfl

section Boundary
open Filter
open scoped Topology Manifold
structure Definer (Ω : Set (E n)) (r : E n → ℝ) : Prop where
 smooth : ContDiff ℝ ∞ r
 negative : ∀ x, x ∈ Ω ↔ r x < 0
 regular : ∀ x ∈ frontier Ω, r x = 0 ∧ fderiv ℝ r x ≠ 0
 positive : ∀ x ∈ frontier Ω, ∀ v : E n,
   fderiv ℝ r x v = 0 → fderiv ℝ r x (Complex.I • v) = 0 → 0 ≤ levi r x v
theorem global_definer (hp : pseudoconvex Ω) : ∃ r, Definer Ω r := by
 obtain ⟨r,⟨U,hu,hc,hr,he,hb⟩,hl⟩ := hp
 obtain ⟨χ,h0,h1,hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
   𝓘(ℝ, E n) (n := ⊤) hu.isClosed_compl isClosed_closure
     (subset_compl_iff_disjoint_left.mp (by simpa using hc : closure Ω ⊆ Uᶜᶜ))
 let s := fun x => χ x * r x + (1 - χ x)
 have heq (x) (hx : x ∈ closure Ω) : s =ᶠ[𝓝 x] r := by
   filter_upwards [h1.filter_mono (nhds_le_nhdsSet hx)] with y hy
   simp [s,hy]
 have hder (x) (hx : x ∈ frontier Ω) :=
   (heq x (frontier_subset_closure hx)).fderiv_eq (𝕜 := ℝ)
 refine ⟨s,?_,?_,?_,?_⟩
 · rw [contDiff_iff_contDiffAt]
   intro x
   by_cases hx : x ∈ U
   · have h : ContDiff ℝ ∞ ⇑χ := contMDiff_iff_contDiff.mp χ.contMDiff
     exact (h.contDiffAt.mul (hr.contDiffAt (hu.mem_nhds hx))).add
       (contDiffAt_const.sub h.contDiffAt)
   · apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
     filter_upwards [h0.filter_mono (nhds_le_nhdsSet (show x ∈ Uᶜ from hx))] with y hy
     simp [s,hy]
 · intro x
   constructor
   · intro hx
     rw [(heq x (subset_closure hx)).eq_of_nhds]
     exact (show x ∈ {z ∈ U | r z < 0} from he ▸ hx).2
   · intro hx
     by_contra hn
     apply hx.not_ge
     by_cases hu' : x ∈ U
     · have hz : 0 ≤ r x := le_of_not_gt fun h => hn (he.symm ▸ (show x ∈ {z ∈ U | r z < 0} from ⟨hu',h⟩))
       exact add_nonneg (mul_nonneg (hχ x).1 hz) (sub_nonneg.mpr (hχ x).2)
     · have hz : χ x = 0 := h0.self_of_nhdsSet x hu'
       simp [s,hz]
 · intro x hx
   rw [(heq x (frontier_subset_closure hx)).eq_of_nhds,hder x hx]
   exact hb x hx
 · intro x hx v hv hi
   rw [hder x hx] at hv hi
   have hh (w : E n) : (fun y => fderiv ℝ s y w) =ᶠ[𝓝 x] (fun y => fderiv ℝ r y w) := by
     filter_upwards [(heq x (frontier_subset_closure hx)).fderiv (𝕜 := ℝ)] with y hy
     rw [hy]
   unfold levi
   rw [(hh v).fderiv_eq (𝕜 := ℝ),(hh (Complex.I • v)).fderiv_eq (𝕜 := ℝ)]
   exact hl x hx v hv hi
variable {r : E n → ℝ} {x : E n}
theorem Definer.level (h : Definer Ω r) (hx : x ∈ frontier Ω) :
   ∀ᶠ y in 𝓝 x, r y = r x → y ∈ frontier Ω := by
 filter_upwards [((h.smooth.continuous_fderiv (by simp)).continuousAt
   (isOpen_ne.mem_nhds (h.regular x hx).2))] with y hy he
 rw [(h.regular x hx).1] at he
 refine ⟨?_,fun hi => ((h.negative y).mp (interior_subset hi)).ne he⟩
 by_contra hn
 have hm : IsLocalMin r y := by
   filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with z hz
   rw [he]
   exact le_of_not_gt fun hneg => hz (subset_closure ((h.negative z).mpr hneg))
 exact hy hm.fderiv_eq_zero
theorem Definer.tangent (h : Definer Ω r) (hx : x ∈ frontier Ω)
   {g : E n → ℝ} (hg : ContDiff ℝ ∞ g) (hz : ∀ y ∈ frontier Ω, g y = 0)
   {v : E n} (hv : fderiv ℝ r x v = 0) : fderiv ℝ g x v = 0 := by
 have hm : IsLocalExtrOn g {y | r y = r x} x := by
   left
   filter_upwards [self_mem_nhdsWithin,(h.level hx).filter_mono nhdsWithin_le_nhds] with y hy he
   exact le_of_eq ((hz x hx).trans (hz y (he hy)).symm)
 obtain ⟨a,b,hab,he⟩ := hm.exists_multipliers_of_hasStrictFDerivAt_1d
   (h.smooth.contDiffAt.hasStrictFDerivAt (by simp)) (hg.contDiffAt.hasStrictFDerivAt (by simp))
 have hb : b ≠ 0 := by
   rintro rfl
   rw [zero_smul,add_zero,smul_eq_zero] at he
   exact hab (Prod.ext (he.resolve_right (h.regular x hx).2) rfl)
 have he' := DFunLike.congr_fun he v
 simpa [hv,hb] using he'
theorem Definer.curvature (h : Definer Ω r) (hx : x ∈ frontier Ω)
   {V : E n → E n} (hs : ContDiff ℝ ∞ V)
   (ht : ∀ y ∈ frontier Ω, fderiv ℝ r y (V y) = 0)
   (hi : ∀ y ∈ frontier Ω, fderiv ℝ r y (Complex.I • V y) = 0) :
   fderiv ℝ r x (fderiv ℝ V x (V x) + Complex.I • fderiv ℝ V x (Complex.I • V x)) =
     -levi r x (V x) := by
 have hd : ContDiff ℝ ∞ (fderiv ℝ r) := h.smooth.fderiv_right (by simp)
 have he {W : E n → E n} (hw : ContDiff ℝ ∞ W)
     (hz : ∀ y ∈ frontier Ω, fderiv ℝ r y (W y) = 0) :
     fderiv ℝ r x (fderiv ℝ W x (W x)) =
     -fderiv ℝ (fun y => fderiv ℝ r y (W x)) x (W x) := by
   have e := h.tangent hx (hd.clm_apply hw) hz (hz x hx)
   have d := hd.differentiable (by simp) x
   rw [fderiv_clm_apply d (hw.differentiable (by simp) x)] at e
   rw [fderiv_clm_apply d (differentiableAt_const _)]
   simpa [eq_neg_iff_add_eq_zero] using e
 have e := he (W := fun y => Complex.I • V y) (hs.const_smul Complex.I) hi
 rw [fderiv_fun_const_smul (hs.differentiable (by simp) x)] at e
 rw [map_add,he hs ht,levi,neg_add]
 exact congrArg (_ + ·) e

theorem integral_bounded {F : Type} [NormedAddCommGroup F] {f : E n → F}
   (hb : Bornology.IsBounded Ω) (hf : Continuous f) : Integrable f (volume.restrict Ω) :=
 (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
theorem Definer.openSet (h : Definer Ω r) : IsOpen Ω := by
 rw [show Ω = {x | r x < 0} from Set.ext h.negative]
 exact isOpen_lt h.smooth.continuous continuous_const
variable {V : E n → E n} {b : E n → ℝ}
def Green (Ω : Set (E n)) (V : E n → E n) (b : E n → ℝ) (φ : E n → ℝ) : Prop :=
 (∫ y in Ω, fderiv ℝ φ y (V y)) = -(∫ y in Ω, b y * φ y)
theorem Green.vanish (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω) (hc : Continuous V)
   (hd : Continuous b) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (he : Green Ω V b φ)
   (hn : ∀ y ∈ Ω, 0 ≤ fderiv ℝ φ y (V y) + b y * φ y)
   (hx : x ∈ closure Ω) : fderiv ℝ φ x (V x) + b x * φ x = 0 := by
 let f := fun y => fderiv ℝ φ y (V y) + b y * φ y
 have h1 := (hφ.continuous_fderiv (by simp)).clm_apply hc
 have h2 : Continuous (fun y => b y * φ y) := hd.mul hφ.continuous
 have hf : Continuous f := h1.add h2
 have hz : (∫ y in Ω, f y) = 0 := by
   unfold f
   rw [integral_add (integral_bounded hb h1) (integral_bounded hb h2),he,neg_add_cancel]
 by_contra hne
 have hu : IsOpen (Function.support f) := isOpen_ne_fun hf continuous_const
 obtain ⟨y,hy⟩ := mem_closure_iff.mp hx _ hu hne
 have hp := (integral_pos_iff_support_of_nonneg_ae
   ((ae_restrict_mem ho.measurableSet).mono hn) (integral_bounded hb hf)).mpr
     (by rw [Measure.restrict_apply hu.measurableSet]; exact (hu.inter ho).measure_pos _ ⟨y,hy⟩)
 exact hp.ne' hz
theorem Definer.normal_le (hr : Definer Ω r) (hb : Bornology.IsBounded Ω)
   (hc : Continuous V) (hd : Continuous b)
   (he : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → Green Ω V b φ)
   (hx : x ∈ frontier Ω) : fderiv ℝ r x (V x) ≤ 0 := by
 by_contra! hp
 let g := fun y : E n => r y - ‖y - x‖ ^ 2
 have hg : ContDiff ℝ ∞ g := hr.smooth.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)
 have eg : fderiv ℝ g x = fderiv ℝ r x := by
   unfold g
   rw [fderiv_fun_sub (hr.smooth.differentiable (by simp) x)
     (show DifferentiableAt ℝ (fun y : E n => ‖y - x‖ ^ 2) x from
       (differentiableAt_id.sub (differentiableAt_const x)).norm_sq (𝕜 := ℝ))]
   have hm : IsLocalMin (fun y : E n => ‖y - x‖ ^ 2) x := by
     exact Eventually.of_forall fun y => by simp
   rw [hm.fderiv_eq_zero,sub_zero]
 let d := fun y => fderiv ℝ g y (V y)
 have hdc : Continuous d := (hg.continuous_fderiv (by simp)).clm_apply hc
 have hdx : 0 < d x := by simpa [d,eg] using hp
 let c := (1 - b x) / d x
 have hec : 0 < c * d x + b x := by
   rw [show c * d x = 1 - b x from div_mul_cancel₀ _ hdx.ne']
   linarith
 obtain ⟨δ,hδ,ha⟩ := Metric.mem_nhds_iff.mp (inter_mem
   (isOpen_lt continuous_const hdc |>.mem_nhds hdx)
   (isOpen_lt continuous_const ((continuous_const.mul hdc).add hd) |>.mem_nhds hec))
 let t := fun y => g y + δ ^ 2
 let F := fun s => Real.smoothTransition s * Real.exp (c * s)
 have ht : ContDiff ℝ ∞ t := hg.add contDiff_const
 have hF : ContDiff ℝ ∞ F := by unfold F; fun_prop
 have calcF (y : E n) :
     fderiv ℝ (F ∘ t) y (V y) + b y * (F ∘ t) y =
     (deriv Real.smoothTransition (t y) * d y +
       Real.smoothTransition (t y) * (c * d y + b y)) * Real.exp (c * t y) := by
   have e := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) (t y)).hasDerivAt
   have ee := (e.mul (((hasDerivAt_id' (t y)).const_mul c).exp)).comp_hasFDerivAt y
     (ht.differentiable (by simp) y).hasFDerivAt
   change HasFDerivAt (F ∘ t) _ y at ee
   rw [ee.fderiv]
   simp only [smul_apply,smul_eq_mul,Function.comp_apply,F,t,
     fderiv_add_const,d]
   ring
 have pos (y) (hy : y ∈ Metric.ball x δ) (hty : 0 < t y) :
     0 < fderiv ℝ (F ∘ t) y (V y) + b y * (F ∘ t) y := by
   rw [calcF]
   exact mul_pos (add_pos_of_nonneg_of_pos
     (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (ha hy).1.le)
     (mul_pos (Real.smoothTransition.pos_of_pos hty) (ha hy).2)) (Real.exp_pos _)
 have hn (y) (hy : y ∈ Ω) : 0 ≤ fderiv ℝ (F ∘ t) y (V y) + b y * (F ∘ t) y := by
   by_cases h : y ∈ Metric.ball x δ
   · by_cases ht' : 0 < t y
     · exact (pos y h ht').le
     rw [calcF,Real.smoothTransition.zero_of_nonpos (not_lt.mp ht'),zero_mul,add_zero]
     exact mul_nonneg (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg
       (ha h).1.le) (Real.exp_pos _).le
   · have hδ' : δ ≤ ‖y - x‖ := by simpa [Metric.mem_ball,dist_eq_norm] using h
     have hh : t y < 0 := by
       unfold t g
       linarith [(hr.negative y).mp hy,pow_le_pow_left₀ hδ.le hδ' 2]
     have ez : F ∘ t =ᶠ[𝓝 y] fun _ => 0 := by
       filter_upwards [isOpen_lt ht.continuous continuous_const |>.mem_nhds hh] with z hz
       simp [F,Real.smoothTransition.zero_of_nonpos (show t z < 0 from hz).le]
     rw [ez.fderiv_eq (𝕜 := ℝ),ez.eq_of_nhds]; simp
 have hφ := hF.comp ht
 exact (pos x (Metric.mem_ball_self hδ) (by simpa [t,g,(hr.regular x hx).1] using pow_pos hδ 2)).ne'
   ((he _ hφ).vanish hb hr.openSet hc hd hφ hn (frontier_subset_closure hx))

def InnerGreen (Ω : Set (E n)) (V : E n → E n) (b : E n → ℝ) : Prop :=
 ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → Green Ω V b φ
theorem Definer.collar (hr : Definer Ω r) (hb : Bornology.IsBounded Ω)
   {f : E n → ℝ} (hf : Continuous f) (hn : ∀ y ∈ frontier Ω, 0 < f y) :
   ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ω, -δ ≤ r y → 0 < f y := by
 let K := closure Ω ∩ {y | f y ≤ 0}
 by_cases hk : K.Nonempty
 · obtain ⟨z,hz,hm⟩ := (hb.isCompact_closure.inter_right
     (isClosed_le hf continuous_const)).exists_isMaxOn hk hr.smooth.continuous.continuousOn
   have hz' : z ∈ Ω := by
     by_contra h
     exact (hn z ⟨hz.1,fun hi => h (interior_subset hi)⟩).not_ge hz.2
   refine ⟨-r z / 2,by linarith [(hr.negative z).mp hz'],fun y hy h => ?_⟩
   by_contra! h'
   have hle : r y ≤ r z := hm (show y ∈ K from ⟨subset_closure hy,h'⟩)
   linarith [(hr.negative z).mp hz']
 · refine ⟨1,one_pos,fun y hy _ => ?_⟩
   exact lt_of_not_ge fun h => hk ⟨y,subset_closure hy,h⟩
def cut (r : E n → ℝ) (m : ℕ) (y : E n) : ℝ :=
 Real.smoothTransition (-(m : ℝ) * r y - 1)
theorem Definer.cut_smooth (hr : Definer Ω r) (m : ℕ) : ContDiff ℝ ∞ (cut r m) :=
 Real.smoothTransition.contDiff.comp ((contDiff_const.mul hr.smooth).sub contDiff_const)
theorem Definer.cut_support (hr : Definer Ω r) (m : ℕ) : tsupport (cut r m) ⊆ Ω := by
 refine (closure_minimal (t := {y | 0 ≤ -(m : ℝ) * r y - 1}) ?_
   (isClosed_le continuous_const ((continuous_const.mul hr.smooth.continuous).sub
     continuous_const))).trans ?_
 · intro y hy
   exact (lt_of_not_ge fun h => hy (Real.smoothTransition.zero_of_nonpos h)).le
 · intro y hy
   apply (hr.negative y).mpr
   change 0 ≤ -(m : ℝ) * r y - 1 at hy
   by_contra! h
   linarith [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) m)) h]
theorem eventually_cut {a : ℝ} (ha : a < 0) :
   ∀ᶠ m : ℕ in atTop, 1 < -(m : ℝ) * a - 1 := by
 filter_upwards [tendsto_natCast_atTop_atTop.eventually
   (eventually_gt_atTop (2 / -a))] with m hm
 linarith [(div_lt_iff₀ (neg_pos.mpr ha)).mp hm]
theorem Definer.cut_limit (hr : Definer Ω r) (hb : Bornology.IsBounded Ω) (hd : Continuous b) :
   Tendsto (fun m => ∫ y in Ω, b y * cut r m y) atTop (𝓝 (∫ y in Ω, b y)) := by
 apply tendsto_integral_of_dominated_convergence (fun y => ‖b y‖)
   (fun m => (hd.mul (hr.cut_smooth m).continuous).aestronglyMeasurable)
   (integral_bounded hb hd).norm
 · intro m
   exact Eventually.of_forall fun y => by
     rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (show 0 ≤ cut r m y from Real.smoothTransition.nonneg _)]
     exact mul_le_of_le_one_right (norm_nonneg _) (Real.smoothTransition.le_one _)
 · filter_upwards [ae_restrict_mem hr.openSet.measurableSet] with y hy
   apply tendsto_const_nhds.congr'
   filter_upwards [eventually_cut ((hr.negative y).mp hy)] with m hm
   simp only [Pi.mul_apply,cut,Real.smoothTransition.one_of_one_le hm.le,mul_one]
theorem Definer.cut_deriv (hr : Definer Ω r) (m : ℕ) (y v : E n) (hv : 0 ≤ fderiv ℝ r y v) :
   fderiv ℝ (cut r m) y v ≤ 0 := by
 let t := fun z => -(m : ℝ) * r z - 1
 have ht : DifferentiableAt ℝ t y := ((hr.smooth.differentiable (by simp) y).const_mul _).sub_const _
 have h := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) (t y)).hasDerivAt
 change fderiv ℝ (Real.smoothTransition ∘ t) y v ≤ 0
 rw [(h.comp_hasFDerivAt y ht.hasFDerivAt).fderiv,smul_apply,smul_eq_mul]
 apply mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg
 unfold t
 rw [fderiv_sub_const,fderiv_const_mul (hr.smooth.differentiable (by simp) y),smul_apply,smul_eq_mul]
 exact mul_nonpos_of_nonpos_of_nonneg (by simp) hv
theorem Definer.strict_flux (hr : Definer Ω r) (hb : Bornology.IsBounded Ω)
   (hc : Continuous V) (hd : Continuous b) (he : InnerGreen Ω V b)
   (hn : ∀ y ∈ frontier Ω, 0 < fderiv ℝ r y (V y)) :
   0 ≤ ∫ y in Ω, b y := by
 obtain ⟨δ,hδ,ha⟩ := hr.collar hb ((hr.smooth.continuous_fderiv (by simp)).clm_apply hc) hn
 apply ge_of_tendsto (hr.cut_limit hb hd)
 filter_upwards [eventually_cut (neg_lt_zero.mpr hδ)] with m hm
 have hs : HasCompactSupport (cut r m) :=
   hb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
     ((hr.cut_support m).trans subset_closure)
 have eg := he _ (hr.cut_smooth m) hs (hr.cut_support m)
 rw [← neg_nonpos,← eg]
 apply integral_nonpos_of_ae
 filter_upwards [ae_restrict_mem hr.openSet.measurableSet] with y hy
 by_cases h : -δ ≤ r y
 · exact hr.cut_deriv m y _ (ha y hy h).le
 · have hlt : 1 < -(m : ℝ) * r y - 1 := by
     linarith [mul_le_mul_of_nonpos_left (not_le.mp h).le
       (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) m))]
   have h1 : cut r m =ᶠ[𝓝 y] fun _ => 1 := by
     filter_upwards [(isOpen_lt continuous_const
       ((continuous_const.mul hr.smooth.continuous).sub continuous_const)).mem_nhds hlt] with z hz
     exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
   simp [h1.fderiv_eq (𝕜 := ℝ)]

theorem outward_field (hr : Definer Ω r) (hb : Bornology.IsBounded Ω) :
   ∃ (W : E n → E n) (d : E n → ℝ), Continuous W ∧ Continuous d ∧ InnerGreen Ω W d ∧
     ∀ y ∈ frontier Ω, 0 < fderiv ℝ r y (W y) := by
 let e := stdOrthonormalBasis ℝ (E n)
 let c := fun i y => fderiv ℝ r y (e i)
 let W := fun y => ∑ i, c i y • e i
 let d := fun y => ∑ i, fderiv ℝ (c i) y (e i)
 have hc (i) : ContDiff ℝ ∞ (c i) :=
   (hr.smooth.fderiv_right (by simp)).clm_apply contDiff_const
 have hd (i) : Continuous (fun y => fderiv ℝ (c i) y (e i)) :=
   ((hc i).continuous_fderiv (by simp)).clm_apply continuous_const
 refine ⟨W,d,continuous_finsetSum _ (fun i _ => (hc i).continuous.smul continuous_const),
   continuous_finsetSum _ (fun i _ => hd i),?_,?_⟩
 · intro φ hφ hs ho
   unfold Green W d
   simp only [map_sum,map_smul,smul_eq_mul,Finset.sum_mul]
   rw [integral_finsetSum,integral_finsetSum,← Finset.sum_neg_distrib]
   · exact Finset.sum_congr rfl fun i _ => smooth_ibp (hc i) hφ hs ho _
   · exact fun i _ => integral_bounded hb ((hd i).mul hφ.continuous)
   · exact fun i _ => integral_bounded hb ((hc i).continuous.mul
       ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const))
 · intro y hy
   have hn : ∃ i, fderiv ℝ r y (e i) ≠ 0 := by
     by_contra! h
     apply (hr.regular y hy).2
     apply ContinuousLinearMap.ext
     intro v
     rw [← e.sum_repr v]
     simp [h]
   obtain ⟨i,hi⟩ := hn
   simp only [W,c,map_sum,map_smul,smul_eq_mul,← sq]
   exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
theorem Definer.flux (hr : Definer Ω r) (hb : Bornology.IsBounded Ω)
   (hc : Continuous V) (hd : Continuous b) (he : InnerGreen Ω V b)
   (hn : ∀ y ∈ frontier Ω, 0 ≤ fderiv ℝ r y (V y)) :
   0 ≤ ∫ y in Ω, b y := by
 obtain ⟨W,d,hw,hd',hwg,hw'⟩ := outward_field hr hb
 have ht : Tendsto (fun t : ℝ => (∫ y in Ω, b y) + t * (∫ y in Ω, d y))
     (𝓝[>] 0) (𝓝 (∫ y in Ω, b y)) := by
   simpa using (show Continuous (fun t : ℝ => (∫ y in Ω, b y) + t * (∫ y in Ω, d y)) by
     fun_prop).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
 apply ge_of_tendsto ht
 filter_upwards [self_mem_nhdsWithin] with t ht'
 have hg : InnerGreen Ω (fun y => V y + t • W y) (fun y => b y + t * d y) := by
   intro φ hφ hs ho
   have hc' := hφ.continuous_fderiv (by simp)
   unfold Green
   simp only [map_add,map_smul,smul_eq_mul,add_mul,mul_assoc]
   rw [integral_add (integral_bounded hb (hc'.clm_apply hc))
       ((integral_bounded hb (hc'.clm_apply hw)).const_mul t),
     integral_add (integral_bounded hb (f := fun y => b y * φ y) (hd.mul hφ.continuous))
       ((integral_bounded hb (f := fun y => d y * φ y) (hd'.mul hφ.continuous)).const_mul t),
     integral_const_mul,integral_const_mul,he φ hφ hs ho,hwg φ hφ hs ho,mul_neg,neg_add]
 have hp := hr.strict_flux hb (V := fun y => V y + t • W y) (b := fun y => b y + t * d y)
   (hc.add (hw.const_smul t)) (hd.add (hd'.const_mul t)) hg
   (fun y hy => by
     rw [map_add,map_smul,smul_eq_mul]
     exact add_pos_of_nonneg_of_pos (hn y hy) (mul_pos ht' (hw' y hy)))
 rwa [integral_add (integral_bounded hb hd) ((integral_bounded hb hd').const_mul t),
   integral_const_mul] at hp
theorem Definer.normal (hr : Definer Ω r) (hb : Bornology.IsBounded Ω)
   (hc : Continuous V) (hd : Continuous b)
   (he : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → Green Ω V b φ)
   (hx : x ∈ frontier Ω) : fderiv ℝ r x (V x) = 0 := by
 refine le_antisymm (hr.normal_le hb hc hd he hx) ?_
 have h := hr.normal_le hb hc.neg hd.neg (fun φ hφ => by
   simpa only [Green,Pi.neg_apply,map_neg,neg_mul,integral_neg,neg_neg,neg_eq_iff_eq_neg]
     using he φ hφ) hx
 simpa using h

abbrev RowField (n : ℕ) := Fin n → E n → ℂ
def field (f : RowField n) (y : E n) : E n := WithLp.toLp 2 fun j => f j y
def rowDiv (f : RowField n) (y : E n) : ℂ := ∑ j, dbarCoeff j (star (f j)) y
def advect (f : RowField n) (g : E n → ℂ) (y : E n) : ℂ :=
 ∑ j, conj (f j y) * dbarCoeff j g y
def bend (f : RowField n) : RowField n := fun k => advect f (f k)
def Regular (f : RowField n) : Prop := ∀ j, ContDiff ℝ ∞ (f j)
variable {f : RowField n} {g : E n → ℂ}
theorem Regular.field (h : Regular f) : ContDiff ℝ ∞ (Hormander.field f) :=
 (contDiff_piLp 2).mpr h
theorem smooth_B (hg : ContDiff ℝ ∞ g) (j : Fin n) : ContDiff ℝ ∞ (dbarCoeff j g) := by
 have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
 unfold dbarCoeff
 fun_prop
theorem Regular.div (h : Regular f) : ContDiff ℝ ∞ (rowDiv f) :=
 ContDiff.sum fun j _ => smooth_B (Complex.conjCLE.contDiff.comp (h j)) j
theorem Regular.bend (h : Regular f) : Regular (Hormander.bend f) := by
 intro k
 unfold Hormander.bend advect
 apply ContDiff.sum
 intro j _
 exact (Complex.conjCLE.contDiff.comp (h j)).mul (smooth_B (h k) j)
theorem expand_field (v : E n) :
   ∑ j, ((v j).re • EuclideanSpace.single j (1 : ℂ) +
     (v j).im • EuclideanSpace.single j Complex.I) = v := by
 ext i
 simp [Pi.single_apply,Complex.real_smul,Finset.sum_add_distrib]
theorem along (v : E n) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
   (L : E n →L[ℝ] F) :
   L v = ∑ j, ((v j).re • L (EuclideanSpace.single j 1) +
     (v j).im • L (EuclideanSpace.single j Complex.I)) := by
 conv => lhs; rw [← expand_field v]
 simp only [map_sum,map_add,map_smul]
theorem advect_apply (f : RowField n) (g : E n → ℂ) (y : E n) :
   advect f g y = (fderiv ℝ g y (field f y) +
     Complex.I * fderiv ℝ g y (Complex.I • field f y)) / 2 := by
 rw [along (field f y),along (Complex.I • field f y),Finset.mul_sum,
   ← Finset.sum_add_distrib,Finset.sum_div]
 refine Finset.sum_congr rfl fun j _ => ?_
 have ec (z : ℂ) : conj z = z.re - z.im * Complex.I := by apply Complex.ext <;> simp
 simp only [field,PiLp.smul_apply,WithLp.ofLp_toLp,smul_eq_mul,Complex.I_mul_re,
   Complex.I_mul_im,Complex.real_smul,dbarCoeff,Complex.ofReal_neg,ec]
 ring_nf
 simp [Complex.I_sq]
 ring
theorem bend_apply (h : Regular f) (y : E n) :
   (2 : ℝ) • field (bend f) y =
     fderiv ℝ (field f) y (field f y) +
       Complex.I • fderiv ℝ (field f) y (Complex.I • field f y) := by
 apply PiLp.ext
 intro k
 have hk : HasFDerivAt (f k) _ y :=
   (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (field f y) k).comp y
     (h.field.differentiable (by simp) y).hasFDerivAt
 change (2 : ℝ) • advect f (f k) y = _
 rw [advect_apply,hk.fderiv,Complex.real_smul]
 simp [PiLp.proj_apply]
 ring

theorem B_sum {ι : Type} (s : Finset ι) {a : ι → E n → ℂ}
   (h : ∀ i, ContDiff ℝ ∞ (a i)) (k : Fin n) (y : E n) :
   dbarCoeff k (fun z => ∑ i ∈ s, a i z) y = ∑ i ∈ s, dbarCoeff k (a i) y := by
 simp only [dbarCoeff,fderiv_fun_sum (fun i (_ : i ∈ s) => (h i).differentiable (by simp) y),
   sum_apply,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]
theorem B_mul {a b : E n → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
   (k : Fin n) (y : E n) :
   dbarCoeff k (fun z => a z * b z) y =
     dbarCoeff k a y * b y + a y * dbarCoeff k b y := by
 simp only [dbarCoeff,fderiv_fun_mul (ha.differentiable (by simp) y)
   (hb.differentiable (by simp) y),add_apply,smul_apply,smul_eq_mul]
 ring
theorem star_deriv (hg : ContDiff ℝ ∞ g) (y v : E n) :
   fderiv ℝ (star g) y v = conj (fderiv ℝ g y v) := by
 change fderiv ℝ (Complex.conjCLE ∘ g) y v = _
 rw [fderiv_comp y Complex.conjCLE.differentiableAt (hg.differentiable (by simp) y),
   Complex.conjCLE.fderiv]
 rfl
theorem star_smooth (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (star g) :=
 Complex.conjCLE.contDiff.comp hg
theorem deriv_B (hg : ContDiff ℝ ∞ g) (j : Fin n) (y v : E n) :
   fderiv ℝ (dbarCoeff j g) y v =
     (fderiv ℝ (fderiv ℝ g) y v (EuclideanSpace.single j 1) +
       Complex.I * fderiv ℝ (fderiv ℝ g) y v (EuclideanSpace.single j Complex.I)) / 2 := by
 have hd := (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
 have h (u : E n) := hd.clm_apply (differentiableAt_const u)
 unfold dbarCoeff
 simp only [div_eq_inv_mul]
 rw [fderiv_const_mul (by exact (h _).add ((h _).const_mul _) : DifferentiableAt ℝ (fun z => fderiv ℝ g z (EuclideanSpace.single j 1) + Complex.I * fderiv ℝ g z (EuclideanSpace.single j Complex.I)) y),fderiv_fun_add (h _) ((h _).const_mul _),
   fderiv_const_mul (h _),fderiv_clm_apply hd (differentiableAt_const _),
   fderiv_clm_apply hd (differentiableAt_const _)]
 simp [mul_add]
def dz (j : Fin n) (g : E n → ℂ) := star (dbarCoeff j (star g))
theorem dz_apply (hg : ContDiff ℝ ∞ g) (j : Fin n) (y : E n) :
   dz j g y = (fderiv ℝ g y (EuclideanSpace.single j 1) -
     Complex.I * fderiv ℝ g y (EuclideanSpace.single j Complex.I)) / 2 := by
 change conj (dbarCoeff j (star g) y) = _
 simp [dbarCoeff,star_deriv hg,sub_eq_add_neg,map_ofNat]
theorem deriv_dz (hg : ContDiff ℝ ∞ g) (j : Fin n) (y v : E n) :
   fderiv ℝ (dz j g) y v =
     (fderiv ℝ (fderiv ℝ g) y v (EuclideanSpace.single j 1) -
       Complex.I * fderiv ℝ (fderiv ℝ g) y v (EuclideanSpace.single j Complex.I)) / 2 := by
 have hd := (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
 have h (u : E n) := hd.clm_apply (differentiableAt_const u)
 rw [show dz j g = _ from funext (dz_apply hg j)]
 simp only [div_eq_inv_mul]
 rw [fderiv_const_mul (by exact (h _).sub ((h _).const_mul _) : DifferentiableAt ℝ (fun z => fderiv ℝ g z (EuclideanSpace.single j 1) - Complex.I * fderiv ℝ g z (EuclideanSpace.single j Complex.I)) y),fderiv_fun_sub (h _) ((h _).const_mul _),
   fderiv_const_mul (h _),fderiv_clm_apply hd (differentiableAt_const _),
   fderiv_clm_apply hd (differentiableAt_const _)]
 simp
theorem mixed (hg : ContDiff ℝ ∞ g) (j k : Fin n) (y : E n) :
   dz k (dbarCoeff j g) y = dbarCoeff j (dz k g) y := by
 have h := (hg.contDiffAt (x := y)).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
 rw [dz_apply (smooth_B hg j),deriv_B hg,deriv_B hg]
 conv => rhs; unfold dbarCoeff; rw [deriv_dz hg,deriv_dz hg]
 rw [h (EuclideanSpace.single k 1) (EuclideanSpace.single j 1),
   h (EuclideanSpace.single k 1) (EuclideanSpace.single j Complex.I),
   h (EuclideanSpace.single k Complex.I) (EuclideanSpace.single j 1),
   h (EuclideanSpace.single k Complex.I) (EuclideanSpace.single j Complex.I)]
 ring
theorem dz_sum {ι : Type} (s : Finset ι) {a : ι → E n → ℂ}
   (h : ∀ i, ContDiff ℝ ∞ (a i)) (k : Fin n) (y : E n) :
   dz k (fun z => ∑ i ∈ s, a i z) y = ∑ i ∈ s, dz k (a i) y := by
 rw [dz_apply (ContDiff.sum (fun i _ => h i))]
 simp only [dz_apply (h _),fderiv_fun_sum (fun i (_ : i ∈ s) => (h i).differentiable (by simp) y),
   sum_apply,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
theorem dz_term {a b : E n → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
   (j k : Fin n) (y : E n) :
   dz k (fun z => conj (a z) * dbarCoeff j b z) y =
     conj (dbarCoeff k a y) * dbarCoeff j b y + conj (a y) * dbarCoeff j (dz k b) y := by
 change dz k (fun x => star a x * dbarCoeff j b x) y = _
 rw [← mixed hb j k,dz_apply ((star_smooth ha).mul (smooth_B hb j)),
   dz_apply (smooth_B hb j)]
 rw [fderiv_fun_mul ((star_smooth ha).differentiable (by simp) y)
   ((smooth_B hb j).differentiable (by simp) y)]
 simp only [add_apply,
   smul_apply,smul_eq_mul,star_deriv ha,Pi.star_apply,Complex.star_def]
 conv => rhs; lhs; lhs; unfold dbarCoeff
 simp only [map_div₀,map_add,map_mul,Complex.conj_I,map_ofNat]
 ring
def crossTerm (f : RowField n) (y : E n) :=
 ∑ k, ∑ j, conj (dbarCoeff k (f j) y) * dbarCoeff j (f k) y
theorem bend_div (h : Regular f) (y : E n) :
   conj (rowDiv (bend f) y) = crossTerm f y + advect f (star (rowDiv f)) y := by
 have he : star (rowDiv f) = fun z => ∑ k, dz k (f k) z := by
   funext z
   simp [rowDiv,dz]
 have e (k) : dz k (bend f k) y =
     ∑ j, (conj (dbarCoeff k (f j) y) * dbarCoeff j (f k) y +
       conj (f j y) * dbarCoeff j (dz k (f k)) y) := by
   unfold bend advect
   rw [dz_sum _ (a := fun j z => conj (f j z) * dbarCoeff j (f k) z)
     (fun j => (star_smooth (h j)).mul (smooth_B (h k) j))]
   exact Finset.sum_congr rfl fun j _ => dz_term (h j) (h k) j k y
 rw [he,rowDiv,map_sum]
 change ∑ k, dz k (bend f k) y = _
 simp only [e,Finset.sum_add_distrib,crossTerm,advect,B_sum _
   (a := fun k => dz k (f k)) (fun k => star_smooth (smooth_B (star_smooth (h k)) k)),Finset.mul_sum]
 rw [Finset.sum_comm (f := fun k j => conj (f j y) * dbarCoeff j (dz k (f k)) y)]

def ComplexGreen (Ω : Set (E n)) (f : RowField n) (g : E n → ℂ) : Prop :=
 (∫ y in Ω, advect f g y) = -(∫ y in Ω, rowDiv f y * g y)
theorem advect_integral (hb : Bornology.IsBounded Ω) (h : Regular f)
   (hg : ContDiff ℝ ∞ g) :
   (∫ y in Ω, advect f g y) =
     ∑ j, ∫ y in Ω, conj (f j y) * dbarCoeff j g y := by
 apply integral_finsetSum
 intro j _
 exact integral_bounded hb ((star_smooth (h j)).continuous.mul (smooth_B hg j).continuous)
theorem rowDiv_integral (hb : Bornology.IsBounded Ω) (h : Regular f)
   (hg : ContDiff ℝ ∞ g) :
   (∫ y in Ω, rowDiv f y * g y) =
     ∑ j, ∫ y in Ω, dbarCoeff j (star (f j)) y * g y := by
 simp only [rowDiv,Finset.sum_mul]
 apply integral_finsetSum
 intro j _
 exact integral_bounded hb ((smooth_B (star_smooth (h j)) j).continuous.mul hg.continuous)
theorem complex_inner (hb : Bornology.IsBounded Ω) (h : Regular f)
   (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (ho : tsupport g ⊆ Ω) :
   ComplexGreen Ω f g := by
 rw [ComplexGreen,advect_integral hb h hg,rowDiv_integral hb h hg,← Finset.sum_neg_distrib]
 refine Finset.sum_congr rfl fun j _ => ?_
 have hc := star_smooth (h j)
 change (∫ y in Ω, star (f j) y * dbarCoeff j g y) = _
 have hi (v : E n) : Integrable (fun y => star (f j) y * fderiv ℝ g y v) (volume.restrict Ω) :=
   integral_bounded hb (hc.continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const))
 have hj (v : E n) : Integrable (fun y => fderiv ℝ (star (f j)) y v * g y) (volume.restrict Ω) :=
   integral_bounded hb (((hc.continuous_fderiv (by simp)).clm_apply continuous_const).mul hg.continuous)
 simp only [dbarCoeff,← mul_div_assoc,div_mul_eq_mul_div,mul_add,add_mul,
   mul_left_comm (star (f j) _) Complex.I,mul_assoc Complex.I]
 rw [integral_div,integral_div,integral_add (hi _) ((hi _).const_mul _),
   integral_add (hj _) ((hj _).const_mul _),integral_const_mul,integral_const_mul,
   smooth_ibp hc hg hs ho,smooth_ibp hc hg hs ho]
 ring
theorem advect_real (f : RowField n) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y : E n) :
   2 * advect f (Complex.ofRealCLM ∘ φ) y =
     ↑(fderiv ℝ φ y (field f y)) + Complex.I * ↑(fderiv ℝ φ y (Complex.I • field f y)) := by
 rw [advect_apply,fderiv_comp y Complex.ofRealCLM.differentiableAt
   (hφ.differentiable (by simp) y),Complex.ofRealCLM.fderiv]
 simp only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply]
 ring
theorem int_re {a : E n → ℂ} (ha : Integrable a (volume.restrict Ω)) :
   (∫ y in Ω, (a y).re) = (∫ y in Ω, a y).re := integral_re ha
theorem int_im {a : E n → ℂ} (ha : Integrable a (volume.restrict Ω)) :
   (∫ y in Ω, (a y).im) = (∫ y in Ω, a y).im := integral_im ha
theorem real_green (hb : Bornology.IsBounded Ω) (h : Regular f)
   {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (he : ComplexGreen Ω f (Complex.ofRealCLM ∘ φ)) :
   Green Ω (field f) (fun y => 2 * (rowDiv f y).re) φ ∧
   Green Ω (fun y => Complex.I • field f y) (fun y => 2 * (rowDiv f y).im) φ := by
 have ha : Integrable (fun y => 2 * advect f (Complex.ofRealCLM ∘ φ) y) (volume.restrict Ω) := by
   refine integral_bounded hb (continuous_const.mul ?_)
   unfold advect
   exact continuous_finsetSum _ (fun j _ => (star_smooth (h j)).continuous.mul
     (smooth_B (Complex.ofRealCLM.contDiff.comp hφ) _).continuous)
 have hd : Integrable (fun y => 2 * (rowDiv f y * (Complex.ofRealCLM ∘ φ) y))
     (volume.restrict Ω) :=
   integral_bounded hb (continuous_const.mul (h.div.continuous.mul
     (Complex.ofRealCLM.continuous.comp hφ.continuous)))
 have e := congrArg (fun z : ℂ => 2 * z) he
 simp only [mul_neg,← integral_const_mul] at e
 have a := congrArg Complex.re e
 have b := congrArg Complex.im e
 rw [← int_re ha,Complex.neg_re,← int_re hd] at a
 rw [← int_im ha,Complex.neg_im,← int_im hd] at b
 constructor
 · simpa [Green,advect_real f hφ,Complex.mul_re,mul_assoc] using a
 · simpa [Green,advect_real f hφ,Complex.mul_im,mul_assoc] using b

theorem regular_flux (hr : Definer Ω r) (hb : Bornology.IsBounded Ω)
   (h : Regular f) (hn : ∀ y ∈ frontier Ω, fderiv ℝ r y (field f y) ≤ 0) :
   (∫ y in Ω, (rowDiv f y).re) ≤ 0 := by
 let d := fun y => 2 * (rowDiv f y).re
 have hc : Continuous d := continuous_const.mul (Complex.continuous_re.comp h.div.continuous)
 have hi : InnerGreen Ω (field f) d := by
   intro φ hφ hs ho
   exact (real_green hb h hφ (complex_inner hb h (Complex.ofRealCLM.contDiff.comp hφ)
     (hs.comp_left (g := Complex.ofRealCLM) rfl)
     ((tsupport_comp_subset (g := Complex.ofRealCLM) rfl _).trans ho))).1
 have e := hr.flux hb h.field.continuous.neg hc.neg (fun φ hφ hs ho => by
   simpa only [Green,Pi.neg_apply,map_neg,neg_mul,integral_neg,neg_neg,neg_eq_iff_eq_neg]
     using hi φ hφ hs ho) (fun y hy => by simpa using hn y hy)
 simp only [Pi.neg_apply,d,integral_neg,integral_const_mul] at e
 linarith
theorem bend_flux (hr : Definer Ω r) (hb : Bornology.IsBounded Ω)
   (h : Regular f) (he : ∀ g : E n → ℂ, ContDiff ℝ ∞ g → ComplexGreen Ω f g) :
   (∫ y in Ω, (rowDiv (bend f) y).re) ≤ 0 := by
 have e (φ : E n → ℝ) (hφ : ContDiff ℝ ∞ φ) :=
   real_green hb h hφ (he _ (Complex.ofRealCLM.contDiff.comp hφ))
 have a (y) (hy : y ∈ frontier Ω) := hr.normal hb h.field.continuous
   (continuous_const.mul (Complex.continuous_re.comp h.div.continuous)) (fun φ hφ => (e φ hφ).1) hy
 have b (y) (hy : y ∈ frontier Ω) := hr.normal hb (h.field.continuous.const_smul Complex.I)
   (continuous_const.mul (Complex.continuous_im.comp h.div.continuous)) (fun φ hφ => (e φ hφ).2) hy
 apply regular_flux hr hb h.bend
 intro y hy
 have eq := hr.curvature hy h.field a b
 rw [← bend_apply h,map_smul,smul_eq_mul] at eq
 linarith [hr.positive y hy _ (a y hy) (b y hy)]
theorem advect_continuous (h : Regular f) (hg : ContDiff ℝ ∞ g) :
   Continuous (advect f g) := by
 unfold advect
 exact continuous_finsetSum _ (fun j _ => (star_smooth (h j)).continuous.mul
   (smooth_B hg _).continuous)
theorem cross_continuous (h : Regular f) : Continuous (crossTerm f) := by
 unfold crossTerm
 exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun j _ =>
   (star_smooth (smooth_B (h j) k)).continuous.mul (smooth_B (h k) j).continuous
theorem row_estimate (hr : Definer Ω r) (hb : Bornology.IsBounded Ω)
   (h : Regular f) (he : ∀ g : E n → ℂ, ContDiff ℝ ∞ g → ComplexGreen Ω f g) :
   (∫ y in Ω, crossTerm f y).re ≤ (∫ y in Ω, rowDiv f y * conj (rowDiv f y)).re := by
 have hd := star_smooth h.div
 have e := he _ hd
 have hn := bend_flux hr hb h he
 have eq : (∫ y in Ω, (rowDiv (bend f) y).re) =
     (∫ y in Ω, crossTerm f y + advect f (star (rowDiv f)) y).re := by
   rw [← int_re (integral_bounded hb
     (show Continuous (fun y => crossTerm f y + advect f (star (rowDiv f)) y) from
       (cross_continuous h).add (advect_continuous h hd)))]
   exact integral_congr_ae (Eventually.of_forall fun y => by simp only [← bend_div h,Complex.conj_re])
 rw [eq,integral_add (integral_bounded hb (cross_continuous h))
   (integral_bounded hb (advect_continuous h hd)),e,Complex.add_re,Complex.neg_re] at hn
 exact sub_nonpos.mp hn
end Boundary

section Exterior
open Filter
theorem sign_conj (L : Idx n) (i : Fin n) : conj (orderSign L i) = orderSign L i := by
 simp [orderSign]
theorem sign_square (L : Idx n) (i : Fin n) : orderSign L i * orderSign L i = 1 := by
 rw [orderSign,← mul_pow,neg_mul_neg,one_mul,one_pow]
theorem sign_insert (K : Idx n) (i j : Fin n) (hj : j ∉ K) :
   orderSign (insert j K) i = (if j < i then -1 else 1) * orderSign K i := by
 unfold orderSign
 rw [Finset.filter_insert]
 split
 · rw [Finset.card_insert_of_notMem (by simp [hj]),pow_succ,mul_comm]
 · rw [one_mul]
def raise (i : Fin n) (u : H Ω) : H Ω :=
 WithLp.toLp 2 fun L => if i ∈ L then orderSign L i • u (L.erase i) else 0
def lower (i : Fin n) (u : H Ω) : H Ω :=
 WithLp.toLp 2 fun K => if i ∈ K then 0 else orderSign K i • u (insert i K)
theorem raise_apply (i : Fin n) (u : H Ω) (L : Idx n) :
   raise i u L = if i ∈ L then orderSign L i • u (L.erase i) else 0 := rfl
theorem lower_apply (i : Fin n) (u : H Ω) (K : Idx n) :
   lower i u K = if i ∈ K then 0 else orderSign K i • u (insert i K) := rfl
theorem car (i j : Fin n) (u : H Ω) :
   lower i (raise j u) + raise j (lower i u) = if i = j then u else 0 := by
 apply PiLp.ext
 intro K
 by_cases e : i = j
 · subst j
   by_cases h : i ∈ K
   · have he := sign_insert (K.erase i) i i (Finset.notMem_erase i K)
     simp only [Finset.insert_erase h,lt_self_iff_false,if_false,one_mul] at he
     simp [raise_apply,lower_apply,h,Finset.insert_erase h,← he,smul_smul,sign_square]
   · simp [raise_apply,lower_apply,h,sign_insert K i i h,smul_smul,sign_square]
 rw [if_neg e]
 by_cases hi : i ∈ K
 · simp [raise_apply,lower_apply,hi,e]
 by_cases hj : j ∈ K
 · have h₁ := sign_insert (K.erase j) i j (Finset.notMem_erase j K)
   rw [Finset.insert_erase hj] at h₁
   have h₂ := sign_insert K j i hi
   simp only [PiLp.add_apply,raise_apply,lower_apply,hi,hj,Finset.mem_insert,
     Finset.mem_erase,if_true,if_false,or_true,and_false,Finset.erase_insert_of_ne e,
     PiLp.zero_apply,smul_smul,h₂,h₁]
   rcases lt_or_gt_of_ne e with h|h
   · simp [h,not_lt.mpr h.le,mul_comm]
   · simp [h,not_lt.mpr h.le,mul_comm]
 · simp [raise_apply,lower_apply,hi,hj,Ne.symm e]
theorem raise_lower (i : Fin n) (u v : H Ω) : ⟪raise i u,v⟫_ℂ = ⟪u,lower i v⟫_ℂ := by
 rw [PiLp.inner_apply,PiLp.inner_apply]
 have hl (K : Idx n) : ⟪raise i u K,v K⟫_ℂ =
     if i ∈ K then ⟪raise i u K,v K⟫_ℂ else 0 := by
   by_cases h : i ∈ K <;> simp [h,raise_apply]
 have hr (K : Idx n) : ⟪u K,lower i v K⟫_ℂ =
     if i ∉ K then ⟪u K,lower i v K⟫_ℂ else 0 := by
   by_cases h : i ∈ K <;> simp [h,lower_apply]
 rw [Finset.sum_congr rfl (fun K _ => hl K),Finset.sum_congr rfl (fun K _ => hr K),
   ← Finset.sum_filter,← Finset.sum_filter]
 refine Finset.sum_bij' (fun K _ => K.erase i) (fun K _ => insert i K) ?_ ?_ ?_ ?_ ?_
 · simp
 · simp
 · exact fun K h => Finset.insert_erase (Finset.mem_filter.mp h).2
 · exact fun K h => Finset.erase_insert (Finset.mem_filter.mp h).2
 · intro K h
   have hi := (Finset.mem_filter.mp h).2
   have he := sign_insert (K.erase i) i i (Finset.notMem_erase i K)
   simp only [Finset.insert_erase hi,lt_self_iff_false,if_false,one_mul] at he
   simp [raise_apply,lower_apply,hi,Finset.insert_erase hi,inner_smul_left,inner_smul_right,
     sign_conj,he]
theorem car_inner (i j : Fin n) (u v : H Ω) :
   ⟪raise i u,raise j v⟫_ℂ + ⟪lower j u,lower i v⟫_ℂ =
     if i = j then ⟪u,v⟫_ℂ else 0 := by
 have he : ⟪lower j u,lower i v⟫_ℂ = ⟪u,raise j (lower i v)⟫_ℂ := by
   rw [← inner_conj_symm,← raise_lower,inner_conj_symm]
 rw [he,raise_lower,← inner_add_right,car]
 split <;> simp
def exterior (d : Fin n → H Ω) : H Ω := ∑ i, raise i (d i)
theorem energy_identity (d : Fin n → H Ω) :
   ‖exterior d‖ ^ 2 + ∑ K, (∑ i, ∑ j, ⟪lower j (d i) K,lower i (d j) K⟫_ℂ).re =
     ∑ i, ‖d i‖ ^ 2 := by
 have e := Finset.sum_congr (s₂ := Finset.univ) rfl (fun i _ =>
   Finset.sum_congr (s₂ := Finset.univ) rfl (fun j _ => car_inner i j (d i) (d j)))
 simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true] at e
 have ex : ⟪exterior d,exterior d⟫_ℂ = ∑ i, ∑ j, ⟪raise i (d i),raise j (d j)⟫_ℂ := by
   simp only [exterior,sum_inner,inner_sum]
   rw [Finset.sum_comm]
 rw [← ex] at e
 simp only [PiLp.inner_apply (lower _ _)] at e
 have swap {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → ι → κ → ℂ) :
     ∑ i, ∑ j, ∑ k, a i j k = ∑ k, ∑ i, ∑ j, a i j k := by
   simp_rw [Finset.sum_comm (f := fun j k => a _ j k)]
   rw [Finset.sum_comm]
 rw [swap] at e
 have hr (v : H Ω) : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := by
   rw [inner_self_eq_norm_sq_to_K]
   change ((‖v‖ : ℂ) ^ 2).re = _
   rw [← Complex.ofReal_pow,Complex.ofReal_re]
 simpa only [Complex.add_re,Complex.re_sum,hr] using congrArg Complex.re e

theorem exterior_apply (d : Fin n → H Ω) (L : Idx n) :
   exterior d L = ∑ i ∈ L, orderSign L i • d i (L.erase i) := by
 simp only [exterior,WithLp.ofLp_sum,Finset.sum_apply,raise_apply,
   ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
theorem exterior_maximal (ho : IsOpen Ω) {q : ℕ} {u : H Ω} (hu : Degree q u)
   {d : Fin n → H Ω} (hg : ∀ L, Grad (u L) (fun k => d k L)) :
   Maximal q u (exterior d) := by
 refine ⟨hu,?_,?_⟩
 · intro L hl
   rw [exterior_apply]
   apply Finset.sum_eq_zero
   intro i hi
   have hn : (L.erase i).card ≠ q := by
     rw [Finset.card_erase_of_mem hi]
     have := Finset.card_pos.mpr ⟨i,hi⟩
     omega
   suffices d i (L.erase i) = 0 by rw [this,smul_zero]
   apply test_separates ho
   intro φ hc hs hφ
   rw [hg _ i φ hc hs hφ,hu _ hn,map_zero,neg_zero]
 · intro L _ φ hc hs hφ
   rw [exterior_apply,map_sum,rhs_sum,← Finset.sum_neg_distrib]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [map_smul,smul_eq_mul,hg _ i φ hc hs hφ,mul_neg]
def derivForm (Ω : Set (E n)) {u : Form n} (hs : Smooth u) (k : Fin n) : H Ω :=
 WithLp.toLp 2 fun L => (test_deriv Ω (hs L).1 (hs L).2 k).toLp _
theorem deriv_rep {u : Form n} (hs : Smooth u) (k : Fin n) (L : Idx n) :
   derivForm Ω hs k L =ᵐ[volume.restrict Ω] dbarCoeff k (u L) :=
 (test_deriv Ω (hs L).1 (hs L).2 k).coeFn_toLp
def slice (u : Form n) (K : Idx n) : RowField n :=
 fun i => if i ∈ K then 0 else orderSign K i • u (insert i K)
theorem slice_regular {u : Form n} (hs : Smooth u) (K : Idx n) : Regular (slice u K) := by
 intro i
 unfold slice
 split
 · exact contDiff_const
 · exact (hs (insert i K)).1.const_smul (orderSign K i)
theorem slice_rep {u : Form n} {v : H Ω} (hu : Rep v u) (K : Idx n) (i : Fin n) :
   lower i v K =ᵐ[volume.restrict Ω] slice u K i := by
 rw [lower_apply,slice]
 split
 · exact Lp.coeFn_zero _ _ _
 · exact (Lp.coeFn_smul _ _).trans ((hu _).const_smul _)
theorem slice_deriv {u : Form n} (hs : Smooth u) (K : Idx n) (i j : Fin n) :
   lower i (derivForm Ω hs j) K =ᵐ[volume.restrict Ω] dbarCoeff j (slice u K i) := by
 rw [lower_apply,slice]
 split
 · refine (Lp.coeFn_zero ℂ 2 (volume.restrict Ω)).trans (Filter.Eventually.of_forall fun y => ?_)
   simp [dbarCoeff]
 · refine (Lp.coeFn_smul _ _).trans ?_
   filter_upwards [deriv_rep (Ω := Ω) hs j (insert i K)] with y hy
   simp only [Pi.smul_apply,hy,dbarCoeff,fderiv_const_smul ((hs _).1.differentiable (by simp) y),
     smul_apply,smul_eq_mul]
   ring
theorem slice_inner {u : Form n} (hs : Smooth u) (K : Idx n) (i j : Fin n) :
   ⟪lower j (derivForm Ω hs i) K,lower i (derivForm Ω hs j) K⟫_ℂ =
     ∫ y in Ω, conj (dbarCoeff i (slice u K j) y) * dbarCoeff j (slice u K i) y := by
 rw [L2.inner_def]
 apply integral_congr_ae
 filter_upwards [slice_deriv (Ω := Ω) hs K j i,slice_deriv (Ω := Ω) hs K i j] with y hi hj
 rw [RCLike.inner_apply,hi,hj,mul_comm]
theorem cross_integral (hb : Bornology.IsBounded Ω) {u : Form n} (hs : Smooth u) (K : Idx n) :
   ∑ i, ∑ j, ⟪lower j (derivForm Ω hs i) K,lower i (derivForm Ω hs j) K⟫_ℂ =
     ∫ y in Ω, crossTerm (slice u K) y := by
 have h := slice_regular hs K
 simp only [slice_inner,crossTerm]
 rw [integral_finsetSum]
 · refine Finset.sum_congr rfl fun i _ => ?_
   rw [integral_finsetSum]
   exact fun j _ => integral_bounded hb
     ((star_smooth (smooth_B (h j) i)).continuous.mul (smooth_B (h i) j).continuous)
 · exact fun i _ => integral_bounded hb (continuous_finsetSum _ fun j _ =>
     (star_smooth (smooth_B (h j) i)).continuous.mul (smooth_B (h i) j).continuous)

theorem axis_right (v : H Ω) (K : Idx n) (x : ScalarL2 Ω) :
   ⟪v,axis K x⟫_ℂ = ⟪v K,x⟫_ℂ := by
 rw [PiLp.inner_apply,Finset.sum_eq_single K]
 · rw [axis_apply,if_pos rfl]
 · intro L _ hl
   rw [axis_apply,if_neg hl,inner_zero_right]
 · simp
theorem wedge_inner (v : H Ω) (K : Idx n) (d : Fin n → ScalarL2 Ω) :
   ⟪v,wedge K d⟫_ℂ = ∑ i, ⟪lower i v K,d i⟫_ℂ := by
 have he : wedge K d = exterior (fun i => axis K (d i)) := by
   apply PiLp.ext
   intro L
   rw [exterior_apply,wedge,WithLp.ofLp_toLp]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [axis_apply]
   split <;> simp
 rw [he,exterior,inner_sum]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [← inner_conj_symm,raise_lower,inner_conj_symm,axis_right]
theorem adjoint_slice (hb : Bornology.IsBounded Ω) {q : ℕ} {u : Form n} {v a : H Ω}
   (hu : Rep v u) (hs : Smooth u) (ha : Adjoint q v a) {K : Idx n} (hk : K.card = q-1)
   {g : E n → ℂ} (hg : ContDiff ℝ ∞ g) (ht : HasCompactSupport g) :
   (∫ y in Ω, advect (slice u K) g y) = ∫ y in Ω, conj (a K y) * g y := by
 have hm : MemLp g 2 (volume.restrict Ω) := hg.continuous.memLp_of_hasCompactSupport ht
 have h := (smooth_grad hg ht hm.coeFn_toLp).maximal K
 rw [hk] at h
 have e := congrArg (starRingEnd ℂ) (ha.test h)
 rw [inner_conj_symm,inner_conj_symm,wedge_inner,axis_right] at e
 rw [advect_integral hb (slice_regular hs K) hg]
 refine Eq.trans ?_ (e.trans ?_)
 · refine Finset.sum_congr rfl fun i _ => ?_
   rw [L2.inner_def]
   apply integral_congr_ae
   filter_upwards [slice_rep hu K i,(test_deriv Ω hg ht i).coeFn_toLp] with y hi hj
   rw [RCLike.inner_apply,hi,hj,mul_comm]
 · rw [L2.inner_def]
   apply integral_congr_ae
   filter_upwards [hm.coeFn_toLp] with y hy
   rw [RCLike.inner_apply,hy,mul_comm]
theorem div_slice (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {q : ℕ} {u : Form n} {v a : H Ω}
   (hu : Rep v u) (hs : Smooth u) (ha : Adjoint q v a) {K : Idx n} (hk : K.card = q-1) :
   (fun y => conj (a K y)) =ᵐ[volume.restrict Ω] fun y => -rowDiv (slice u K) y := by
 have h := slice_regular hs K
 have hm := (Lp.memLp (a K)).star
 have hd : MemLp (rowDiv (slice u K)) 2 (volume.restrict Ω) :=
   memLp_finsetSum _ fun i _ => test_deriv Ω (star_smooth (h i))
     (HasCompactSupport.comp_left (g := ⇑Complex.conjCLE) (by
       unfold slice
       split
       · exact HasCompactSupport.zero
       · exact (hs (insert i K)).2.comp_left (g := fun w : ℂ => orderSign K i • w) (smul_zero _)) (map_zero _)) i
 have he : hm.toLp _ = -(hd.toLp _) := by
   apply sub_eq_zero.mp
   apply test_separates ho
   intro g hg ht hφ
   have hg' : MemLp g 2 (volume.restrict Ω) := hg.continuous.memLp_of_hasCompactSupport ht
   rw [map_sub,map_neg,test_apply hg' hm.coeFn_toLp,test_apply hg' hd.coeFn_toLp,sub_eq_zero]
   exact (adjoint_slice hb hu hs ha hk hg ht).symm.trans (complex_inner hb h hg ht hφ)
 have he' := hm.coeFn_toLp.symm
 rw [he] at he'
 exact he'.trans ((Lp.coeFn_neg _).trans hd.coeFn_toLp.neg)
theorem slice_green (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {q : ℕ} {u : Form n} {v a : H Ω}
   (hu : Rep v u) (hs : Smooth u) (ha : Adjoint q v a) {K : Idx n} (hk : K.card = q-1)
   (g : E n → ℂ) (hg : ContDiff ℝ ∞ g) : ComplexGreen Ω (slice u K) g := by
 obtain ⟨R,hR⟩ := hb.exists_norm_le
 let χ : ContDiffBump (0 : E n) := ⟨|R| + 1, |R| + 2,by positivity,by linarith⟩
 let p := fun y => (χ y : ℂ) * g y
 have hp : ContDiff ℝ ∞ p := (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul hg
 have ht : HasCompactSupport p := HasCompactSupport.mul_right
   (χ.hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl)
 have eq (y : E n) (hy : y ∈ Ω) : p =ᶠ[nhds y] g := by
   have hball : y ∈ Metric.ball 0 χ.rIn := by
     rw [Metric.mem_ball,dist_zero_right]
     exact lt_of_le_of_lt ((hR y hy).trans (le_abs_self _)) (lt_add_one _)
   filter_upwards [Metric.isOpen_ball.mem_nhds hball] with z hz
   simp [p,χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
 unfold ComplexGreen
 refine Eq.trans ?_ ((adjoint_slice hb hu hs ha hk hp ht).trans ?_)
 · apply integral_congr_ae
   filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
   simp only [advect,dbarCoeff,(eq y hy).fderiv_eq (𝕜 := ℝ)]
 · rw [← integral_neg]
   apply integral_congr_ae
   filter_upwards [ae_restrict_mem ho.measurableSet,div_slice ho hb hu hs ha hk] with y hy hd
   simp only [hd,(eq y hy).eq_of_nhds,neg_mul]

theorem slice_energy (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {q : ℕ} {u : Form n}
   {v a : H Ω} (hu : Rep v u) (hs : Smooth u) (ha : Adjoint q v a)
   {K : Idx n} (hk : K.card = q-1) :
   (∫ y in Ω, rowDiv (slice u K) y * conj (rowDiv (slice u K) y)).re = ‖a K‖ ^ 2 := by
 have he : (∫ y in Ω, rowDiv (slice u K) y * conj (rowDiv (slice u K) y)) = ⟪a K,a K⟫_ℂ := by
   rw [L2.inner_def]
   apply integral_congr_ae
   filter_upwards [div_slice ho hb hu hs ha hk] with y hy
   change conj (a K y) = -rowDiv (slice u K) y at hy
   rw [RCLike.inner_apply,show rowDiv (slice u K) y = -conj (a K y) by rw [hy,neg_neg],map_neg,starRingEnd_self_apply,
     neg_mul_neg,mul_comm]
 rw [he,inner_self_eq_norm_sq_to_K]
 change ((‖a K‖ : ℂ) ^ 2).re = _
 rw [← Complex.ofReal_pow,Complex.ofReal_re]
theorem slice_bound (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {r : E n → ℝ}
   (hr : Definer Ω r) {q : ℕ} {u : Form n} {v a : H Ω} (hu : Rep v u) (hs : Smooth u)
   (ha : Adjoint q v a) (K : Idx n) :
   (∑ i, ∑ j, ⟪lower j (derivForm Ω hs i) K,lower i (derivForm Ω hs j) K⟫_ℂ).re ≤ ‖a K‖ ^ 2 := by
 by_cases hk : K.card = q-1
 · rw [cross_integral hb hs K,← slice_energy ho hb hu hs ha hk]
   exact row_estimate hr hb (slice_regular hs K) (slice_green ho hb hu hs ha hk)
 have he (i j : Fin n) : lower j (derivForm Ω hs i) K = 0 := by
   rw [lower_apply]
   split
   · rfl
   rename_i hj
   have hl : (insert j K).card ≠ q := by
     rw [Finset.card_insert_of_notMem hj]
     omega
   suffices derivForm Ω hs i (insert j K) = 0 by rw [this,smul_zero]
   apply test_separates ho
   intro φ hc ht hφ
   have h := smooth_grad (hs _).1 (hs _).2 (hu (insert j K)) i φ hc ht hφ
   rw [ha.1 _ hl,map_zero,neg_zero] at h
   exact h
 simp [he]
theorem smoothMorrey (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
   (hp : pseudoconvex Ω) (q : ℕ) : SmoothMorrey Ω q := by
 obtain ⟨r,hr⟩ := global_definer hp
 intro z u hu hs J _
 have hz : Joint Ω q z.val := z.property
 have hd : Maximal q z.val.1 (exterior (derivForm Ω hs)) :=
   exterior_maximal ho hz.1.1 fun L => smooth_grad (hs L).1 (hs L).2 (hu L)
 have he := hz.1.unique ho hd
 rw [WithLp.prod_norm_sq_eq_of_L2]
 change _ ≤ ‖z.val.2.ofLp.1‖ ^ 2 + ‖z.val.2.ofLp.2‖ ^ 2
 rw [he]
 refine le_trans (b := ∑ i, ‖derivForm Ω hs i‖ ^ 2) ?_ ?_
 · refine Finset.sum_le_sum fun i _ => ?_
   have h := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (derivForm Ω hs i) J) 2
   simpa only [derivForm,WithLp.ofLp_toLp,Lp.norm_toLp] using h
 · rw [← energy_identity,PiLp.norm_sq_eq_of_L2 _ z.val.2.ofLp.2]
   exact add_le_add le_rfl (Finset.sum_le_sum fun K _ => slice_bound ho hb hr hu hs hz.2 K)
theorem from_density
   (density : ∀ (n : ℕ), 1 ≤ n → ∀ Ω : Set (E n), IsOpen Ω → IsConnected Ω →
     Bornology.IsBounded Ω → pseudoconvex Ω → ∀ q : ℕ, 1 ≤ q → q < n → SmoothDensity Ω q) :
   OMA.R_arxiv_2504_03562_R1_H2_R2.H1 :=
 from_boundary_lemmas density fun _ _ _ ho _ hb hp q _ _ => smoothMorrey ho hb hp q
end Exterior

section Approximation
theorem total_of_bounded_approximation {X Y : Type}
   [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
   [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
   (A : X →L[ℂ] Y) (hi : Function.Injective A) (S : Submodule ℂ X)
   (ha : ∀ x : X, ∃ C : ℝ, A x ∈ closure (A '' {s : X | s ∈ S ∧ ‖s‖ ≤ C})) :
   Dense (S : Set X) := by
 have ht : (ContinuousLinearMap.adjoint A).range.topologicalClosure = ⊤ := by
   rw [← A.orthogonal_ker,show A.ker = ⊥ from LinearMap.ker_eq_bot.mpr hi,Submodule.bot_orthogonal_eq_top]
 suffices Sᗮ = ⊥ by
   intro x
   change x ∈ S.topologicalClosure
   rw [← Submodule.orthogonal_orthogonal_eq_closure,this,Submodule.bot_orthogonal_eq_top]
   exact Submodule.mem_top
 apply (Submodule.eq_bot_iff _).mpr
 intro x hx
 obtain ⟨C,hC⟩ := ha x
 have h (z : X) (hz : z ∈ (ContinuousLinearMap.adjoint A).range) :
     ‖⟪x,z⟫_ℂ‖ ≤ C * ‖z - x‖ := by
   obtain ⟨y,rfl⟩ := hz
   change ‖⟪x,ContinuousLinearMap.adjoint A y⟫_ℂ‖ ≤ C * ‖ContinuousLinearMap.adjoint A y - x‖
   rw [ContinuousLinearMap.adjoint_inner_right]
   refine closure_minimal (t := {a : Y | ‖⟪a,y⟫_ℂ‖ ≤ C * ‖ContinuousLinearMap.adjoint A y - x‖})
     ?_ (isClosed_le (by fun_prop) continuous_const) hC
   rintro _ ⟨s,⟨hs,hn⟩,rfl⟩
   change ‖⟪A s,y⟫_ℂ‖ ≤ _
   have he : ⟪s,ContinuousLinearMap.adjoint A y - x⟫_ℂ = ⟪A s,y⟫_ℂ := by
     rw [inner_sub_right,hx s hs,sub_zero,ContinuousLinearMap.adjoint_inner_right]
   rw [← he]
   exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
 have he : x ∈ (ContinuousLinearMap.adjoint A).range.topologicalClosure :=
   ht.symm ▸ Submodule.mem_top
 have hn : ‖⟪x,x⟫_ℂ‖ ≤ C * ‖x - x‖ :=
   closure_minimal (t := {z : X | ‖⟪x,z⟫_ℂ‖ ≤ C * ‖z - x‖})
     (fun z hz => h z hz) (isClosed_le (by fun_prop) (by fun_prop)) he
 simpa using hn
def graphForm (Ω : Set (E n)) (q : ℕ) : formDomain Ω q →L[ℂ] H Ω :=
 (ContinuousLinearMap.fst ℂ (H Ω) (Energy Ω)).comp
   ((WithLp.prodContinuousLinearEquiv 2 ℂ (H Ω) (Energy Ω)).toContinuousLinearMap.comp
     (formDomain Ω q).subtypeL)
def smoothSpace (Ω : Set (E n)) (q : ℕ) : Submodule ℂ (formDomain Ω q) where
 carrier := {z | ∃ u, Rep (graphForm Ω q z) u ∧ Smooth u}
 zero_mem' := by
   refine ⟨0,fun J => ?_,fun J => ⟨contDiff_const,HasCompactSupport.zero⟩⟩
   rw [map_zero]
   exact Lp.coeFn_zero _ _ _
 add_mem' := by
   rintro z w ⟨u,hu,hs⟩ ⟨v,hv,ht⟩
   refine ⟨u+v,fun J => ?_,fun J => ⟨(hs J).1.add (ht J).1,(hs J).2.add (ht J).2⟩⟩
   rw [map_add,PiLp.add_apply]
   exact (Lp.coeFn_add _ _).trans ((hu J).add (hv J))
 smul_mem' := by
   rintro c z ⟨u,hu,hs⟩
   refine ⟨c • u,fun J => ?_,fun J => ⟨(hs J).1.const_smul c,
     (hs J).2.comp_left (g := fun w : ℂ => c • w) (smul_zero _)⟩⟩
   rw [map_smul,PiLp.smul_apply]
   exact (Lp.coeFn_smul _ _).trans ((hu J).const_smul _)
def BoundedApproximation (Ω : Set (E n)) (q : ℕ) : Prop :=
 ∀ z : formDomain Ω q, ∃ C : ℝ, graphForm Ω q z ∈ closure
   (graphForm Ω q '' {s : formDomain Ω q | s ∈ smoothSpace Ω q ∧ ‖s‖ ≤ C})
def asGraph {q : ℕ} (z : formDomain Ω q) : graph Ω q := ⟨z.val.ofLp,z.property⟩
theorem form_injective (ho : IsOpen Ω) (q : ℕ) : Function.Injective (graphForm Ω q) := by
 intro z w he
 have e : asGraph z = asGraph w := graph_injective ho q he
 exact Subtype.ext (congrArg (WithLp.toLp 2) (congrArg Subtype.val e))
theorem smoothSpace_dense (ho : IsOpen Ω) {q : ℕ} (h : BoundedApproximation Ω q) :
   Dense (smoothSpace Ω q : Set (formDomain Ω q)) := by
 let : CompleteSpace (formDomain Ω q) := formDomain_complete Ω q
 let inst : InnerProductSpace ℂ (formDomain Ω q) := inferInstance
 exact @total_of_bounded_approximation (formDomain Ω q) (H Ω) _ inst _ _ _ _
   (graphForm Ω q) (form_injective ho q) (smoothSpace Ω q) h
theorem smoothDensity_of_bounded (ho : IsOpen Ω) {q : ℕ} (h : BoundedApproximation Ω q) :
   SmoothDensity Ω q := by
 let F : formDomain Ω q → graph Ω q := asGraph
 have hc : Continuous F :=
   ((WithLp.prodContinuousLinearEquiv 2 ℂ (H Ω) (Energy Ω)).continuous.comp
     (continuous_subtype_val (p := fun z => z ∈ formDomain Ω q))).subtype_mk (fun z => z.property)
 have hf : Function.Surjective F := fun z => ⟨⟨WithLp.toLp 2 z.val,z.property⟩,rfl⟩
 have hd := smoothSpace_dense ho h
 apply Dense.mono _ (hf.denseRange.dense_image hc hd)
 rintro _ ⟨s,hs,rfl⟩
 exact hs
end Approximation

section BoundaryTest
open Filter
open scoped Topology
def coDiv (u : Form n) (K : Idx n) : E n → ℂ := rowDiv (slice u K)
def homogeneous (u : Form n) (q : ℕ) : Prop := ∀ J : Idx n, J.card ≠ q → u J = 0
def supportedIn (u : Form n) (Ω : Set (E n)) : Prop := ∀ J, tsupport (u J) ⊆ Ω
theorem reindex_test (F : Idx n → Fin n → ℂ) :
   ∑ L : Idx n, ∑ i ∈ L, F L i =
     ∑ K : Idx n, ∑ i : Fin n, if i ∈ K then 0 else F (insert i K) i := by
 have he (L : Idx n) : ∑ i ∈ L, F L i = ∑ i, if i ∈ L then F L i else 0 := by
   rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
 simp_rw [he]
 rw [Finset.sum_comm,Finset.sum_comm (f := fun K i => if i ∈ K then 0 else F (insert i K) i)]
 refine Finset.sum_congr rfl fun i _ => ?_
 have hnot (K : Idx n) : (if i ∈ K then 0 else F (insert i K) i) =
     if i ∉ K then F (insert i K) i else 0 := by simp
 simp_rw [hnot]
 rw [← Finset.sum_filter,← Finset.sum_filter]
 refine Finset.sum_bij' (fun K _ => K.erase i) (fun K _ => insert i K) ?_ ?_ ?_ ?_ ?_
 · simp
 · simp
 · exact fun K h => Finset.insert_erase (Finset.mem_filter.mp h).2
 · exact fun K h => Finset.erase_insert (Finset.mem_filter.mp h).2
 · intro K h
   rw [Finset.insert_erase (Finset.mem_filter.mp h).2]
theorem B_slice {u : Form n} (hs : Smooth u) (K : Idx n) (i : Fin n) (y : E n) :
   dbarCoeff i (star (slice u K i)) y = if i ∈ K then 0 else
     orderSign K i * dbarCoeff i (star (u (insert i K))) y := by
 by_cases hi : i ∈ K
 · simp [slice,hi,dbarCoeff]
 have e : star (slice u K i) = orderSign K i • star (u (insert i K)) := by
   funext z
   simp [slice,hi,sign_conj]
 rw [e,if_neg hi]
 simp only [dbarCoeff,fderiv_const_smul ((star_smooth (hs _).1).differentiable (by simp) y),
   smul_apply,smul_eq_mul]
 ring
theorem interior_test {q : ℕ} {u v w : Form n} (hs : Smooth u) (ht : supportedIn u Ω)
   (hu : homogeneous u (q+1)) (hw : dbarGraph Ω q v w) :
   pairing Ω w u = -(∑ K, ∫ y in Ω, v K y * coDiv u K y) := by
 let F := fun (L : Idx n) i => orderSign L i *
   ∫ y in Ω, v (L.erase i) y * dbarCoeff i (star (u L)) y
 have he (L : Idx n) : (∫ y in Ω, w L y * conj (u L y)) = -(∑ i ∈ L, F L i) := by
   by_cases h : L.card = q+1
   · exact hw.2.2 L h _ (star_smooth (hs L).1) ((hs L).2.comp_left
       (g := ⇑Complex.conjCLE) (map_zero _))
       ((tsupport_comp_subset (g := ⇑Complex.conjCLE) (map_zero _) _).trans (ht L))
   · simp [hu L h,F,dbarCoeff]
 rw [pairing,Finset.sum_congr rfl (fun L _ => he L),Finset.sum_neg_distrib,reindex_test]
 congr 1
 refine Finset.sum_congr rfl fun K _ => ?_
 simp only [coDiv,rowDiv,Finset.mul_sum]
 rw [integral_finsetSum]
 · refine Finset.sum_congr rfl fun i _ => ?_
   simp only [B_slice hs]
   by_cases hi : i ∈ K
   · simp [hi]
   · simp only [hi,if_false,F,Finset.erase_insert hi,sign_insert K i i hi,
       lt_self_iff_false,one_mul,mul_left_comm (v K _) (orderSign K i),integral_const_mul]
 · intro i _
   simp only [B_slice hs]
   by_cases hi : i ∈ K
   · simp [hi]
   · simp only [hi,if_false]
     exact (hw.1.1 K).integrable_mul ((test_deriv Ω (star_smooth (hs _).1)
       ((hs _).2.comp_left (g := ⇑Complex.conjCLE) (map_zero _)) i).const_mul _)

def cutForm (p : E n → ℝ) (u : Form n) : Form n :=
 fun J y => (p y : ℂ) * u J y
theorem cut_slice (p : E n → ℝ) (u : Form n) (K : Idx n) (i : Fin n) :
   star (slice (cutForm p u) K i) =
     fun y => star (slice u K i) y * (Complex.ofRealCLM ∘ p) y := by
 funext y
 by_cases hi : i ∈ K
 · simp [slice,hi]
 · simp [slice,hi,cutForm]; ring
theorem cut_div {p : E n → ℝ} (hp : ContDiff ℝ ∞ p) {u : Form n}
   (hu : Smooth u) (K : Idx n) (y : E n) :
   coDiv (cutForm p u) K y = coDiv u K y * (p y : ℂ) +
     advect (slice u K) (Complex.ofRealCLM ∘ p) y := by
 simp only [coDiv,rowDiv,cut_slice,B_mul (star_smooth (slice_regular hu K _))
   (Complex.ofRealCLM.contDiff.comp hp),Finset.sum_add_distrib,Finset.sum_mul]
 rfl
variable {r : E n → ℝ}
def NormalBound (Ω : Set (E n)) (r : E n → ℝ) (u : Form n) : Prop :=
 ∀ K, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Ω,
   ‖advect (slice u K) (Complex.ofRealCLM ∘ r) y‖ ≤ C * (-r y)
theorem cut_advect (hr : Definer Ω r) (f : RowField n) (m : ℕ) (y : E n) :
   advect f (Complex.ofRealCLM ∘ cut r m) y =
     ↑(deriv Real.smoothTransition (-(m : ℝ) * r y - 1) * -(m : ℝ)) *
       advect f (Complex.ofRealCLM ∘ r) y := by
 let t := fun z => -(m : ℝ) * r z - 1
 have ht : DifferentiableAt ℝ t y := ((hr.smooth.differentiable (by simp) y).const_mul _).sub_const _
 have h := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) (t y)).hasDerivAt
 have e (v : E n) : fderiv ℝ (cut r m) y v =
     (deriv Real.smoothTransition (-(m : ℝ) * r y - 1) * -(m : ℝ)) * fderiv ℝ r y v := by
   change fderiv ℝ (Real.smoothTransition ∘ t) y v = _
   rw [(h.comp_hasFDerivAt y ht.hasFDerivAt).fderiv,smul_apply,smul_eq_mul]
   unfold t
   rw [fderiv_sub_const,fderiv_const_mul (hr.smooth.differentiable (by simp) y),smul_apply,smul_eq_mul]
   exact (mul_assoc _ _ _).symm
 apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
 rw [advect_real f (hr.cut_smooth m),mul_left_comm (2 : ℂ),advect_real f hr.smooth,e,e]
 push_cast
 ring
theorem transition_bound :
   ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → ‖deriv Real.smoothTransition (t - 1)‖ * t ≤ B := by
 have hc := (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
 obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
   (f := fun t => deriv Real.smoothTransition (t - 1) * t)
   ((hc.comp (continuous_id.sub continuous_const)).mul continuous_id).continuousOn
 refine ⟨max B 0,le_max_right _ _,fun t ht => ?_⟩
 rcases le_or_gt t 2 with h|h
 · have e := hB t ⟨ht,h⟩
   rw [norm_mul,Real.norm_of_nonneg ht] at e
   exact e.trans (le_max_left _ _)
 · have he : Real.smoothTransition =ᶠ[nhds (t - 1)] fun _ => 1 := by
     filter_upwards [lt_mem_nhds (show 1 < t - 1 by linarith)] with s hs
     exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
   simp [he.deriv_eq]
theorem cut_error {u : Form n} (hr : Definer Ω r) (hn : NormalBound Ω r u) (K : Idx n) :
   ∃ D : ℝ, ∀ m : ℕ, ∀ y ∈ Ω, ‖advect (slice u K) (Complex.ofRealCLM ∘ cut r m) y‖ ≤ D := by
 obtain ⟨C,hC,h⟩ := hn K
 obtain ⟨B,_,hB⟩ := transition_bound
 refine ⟨B*C,fun m y hy => ?_⟩
 rw [cut_advect hr,norm_mul,Complex.norm_real,norm_mul,norm_neg,
   Real.norm_of_nonneg (Nat.cast_nonneg m)]
 refine (mul_le_mul_of_nonneg_left (h y hy) (by positivity)).trans ?_
 have e := mul_le_mul_of_nonneg_right
   (hB (-(m : ℝ) * r y) (mul_nonneg_of_nonpos_of_nonpos (by simp)
     ((hr.negative y).mp hy).le)) hC
 convert e using 1
 ring

theorem bounded_test_limit (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
   {v : E n → ℂ} (hv : MemLp v 2 (volume.restrict Ω))
   {p : ℕ → E n → ℂ} {g : E n → ℂ}
   (hc : ∀ m, Continuous (p m))
   (hbound : ∃ C : ℝ, ∀ m, ∀ y ∈ Ω, ‖p m y‖ ≤ C)
   (he : ∀ y ∈ Ω, ∀ᶠ m : ℕ in atTop, p m y = g y) :
   Tendsto (fun m => ∫ y in Ω, v y * p m y) atTop (𝓝 (∫ y in Ω, v y * g y)) := by
 obtain ⟨C,hC⟩ := hbound
 let : IsFiniteMeasure (volume.restrict Ω) := ⟨by
   rw [Measure.restrict_apply_univ]
   exact hb.measure_lt_top⟩
 apply tendsto_integral_of_dominated_convergence (fun y => ‖v y‖ * C)
   (fun m => hv.aestronglyMeasurable.mul (hc m).aestronglyMeasurable)
   ((hv.integrable (by norm_num)).norm.mul_const _)
 · intro m
   filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
   simp only [Pi.mul_apply,norm_mul]
   exact mul_le_mul_of_nonneg_left (hC m y hy) (norm_nonneg _)
 · filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
   exact tendsto_const_nhds.congr' ((he y hy).mono fun m hm => by simp only [Pi.mul_apply,hm])
theorem cut_local (hr : Definer Ω r) {y : E n} (hy : y ∈ Ω) :
   ∀ᶠ m : ℕ in atTop, cut r m =ᶠ[𝓝 y] fun _ => 1 := by
 filter_upwards [eventually_cut ((hr.negative y).mp hy)] with m hm
 filter_upwards [(isOpen_lt continuous_const
   ((continuous_const.mul hr.smooth.continuous).sub continuous_const)).mem_nhds hm] with z hz
 exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
theorem cut_smooth_form (hr : Definer Ω r) {u : Form n} (hs : Smooth u) (m : ℕ) :
   Smooth (cutForm (cut r m) u) := fun J =>
 ⟨(Complex.ofRealCLM.contDiff.comp (hr.cut_smooth m)).mul (hs J).1,
   HasCompactSupport.mul_left (hs J).2⟩
theorem cut_pair_limit (hr : Definer Ω r) (hb : Bornology.IsBounded Ω) {u w : Form n}
   (hs : Smooth u) (hw : ∀ J, MemLp (w J) 2 (volume.restrict Ω)) :
   Tendsto (fun m => pairing Ω w (cutForm (cut r m) u)) atTop (𝓝 (pairing Ω w u)) := by
 unfold pairing
 apply tendsto_finsetSum
 intro J _
 apply bounded_test_limit hr.openSet hb (hw J)
 · exact fun m => (star_smooth (cut_smooth_form hr hs m J).1).continuous
 · obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (hs J).1.continuous.continuousOn
   refine ⟨C,fun m y hy => ?_⟩
   rw [RCLike.norm_conj,cutForm,norm_mul,Complex.norm_real,Real.norm_of_nonneg
     (show 0 ≤ cut r m y from Real.smoothTransition.nonneg _)]
   exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
     (hC y (subset_closure hy))
 · intro y hy
   filter_upwards [cut_local hr hy] with m hm
   simp [cutForm,hm.eq_of_nhds]
theorem cut_div_limit (hr : Definer Ω r) (hb : Bornology.IsBounded Ω) {u v : Form n}
   (hs : Smooth u) (hn : NormalBound Ω r u) (hv : ∀ K, MemLp (v K) 2 (volume.restrict Ω)) :
   Tendsto (fun m => -(∑ K, ∫ y in Ω, v K y * coDiv (cutForm (cut r m) u) K y))
     atTop (𝓝 (-(∑ K, ∫ y in Ω, v K y * coDiv u K y))) := by
 apply Tendsto.neg
 apply tendsto_finsetSum
 intro K _
 apply bounded_test_limit hr.openSet hb (hv K)
 · exact fun m => (slice_regular (cut_smooth_form hr hs m) K).div.continuous
 · obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn
     (slice_regular hs K).div.continuous.continuousOn
   obtain ⟨D,hD⟩ := cut_error hr hn K
   refine ⟨C+D,fun m y hy => ?_⟩
   rw [cut_div (hr.cut_smooth m) hs]
   refine (norm_add_le _ _).trans (add_le_add ?_ (hD m y hy))
   rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg
     (show 0 ≤ cut r m y from Real.smoothTransition.nonneg _)]
   exact (mul_le_of_le_one_right (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
     (hC y (subset_closure hy))
 · intro y hy
   filter_upwards [cut_local hr hy] with m hm
   rw [cut_div (hr.cut_smooth m) hs,hm.eq_of_nhds]
   have h1 : (Complex.ofRealCLM ∘ cut r m) =ᶠ[𝓝 y] fun _ => 1 := by
     filter_upwards [hm] with z hz
     simp [hz]
   simp [advect,dbarCoeff,h1.fderiv_eq (𝕜 := ℝ)]
theorem green_maximal (hr : Definer Ω r) (hb : Bornology.IsBounded Ω)
   {q : ℕ} {u v w : Form n} (hs : Smooth u) (hu : homogeneous u (q+1))
   (hn : NormalBound Ω r u) (hw : dbarGraph Ω q v w) :
   pairing Ω w u = -(∑ K, ∫ y in Ω, v K y * coDiv u K y) := by
 apply tendsto_nhds_unique (cut_pair_limit hr hb hs hw.2.1.1)
 apply (cut_div_limit hr hb hs hn hw.1.1).congr'
 refine Eventually.of_forall fun m => Eq.symm (interior_test (cut_smooth_form hr hs m) ?_ ?_ hw)
 · intro J
   exact tsupport_mul_subset_left.trans
     ((tsupport_comp_subset (g := Complex.ofRealCLM) rfl _).trans (hr.cut_support m))
 · intro J hj
   funext y
   simp [cutForm,hu J hj]

end BoundaryTest

open Finset (mul_sum sum_mul sum_add_distrib sum_sub_distrib sum_comm sum_eq_zero sum_le_sum single_le_sum sum_nonneg sum_neg_distrib)
open Metric (thickening cthickening closedBall isOpen_thickening mem_closedBall mem_cthickening_iff mem_thickening_iff cthickening_subset_thickening' thickening_mono cthickening_mono)
open ENNReal (ofReal toReal_mono toReal_add toReal_nonneg ofReal_ne_top ofReal_add ofReal_mul)
theorem evA {α:Type*} {l:Filter α} {p:α → Prop} (h:∀ x,p x) : ∀ᶠ x in l,p x := Filter.Eventually.of_forall h
theorem zNT {α β:Type*} [TopologicalSpace α] [Zero β] {f:α → β} {x:α} (h:x ∉ tsupport f) : f x = 0 := image_eq_zero_of_notMem_tsupport h
theorem fdNT {G F:Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F] {f:G → F} {x:G} (h:x ∉ tsupport f) : fderiv ℝ f x = 0 := fderiv_of_notMem_tsupport ℝ h
theorem fSC {ι β:Type*} [AddCommMonoid β] {s:Finset ι} {f g:ι → β} (h:∀ x ∈ s,f x = g x) : ∑ x ∈ s,f x = ∑ x ∈ s,g x := Finset.sum_congr rfl h
theorem icT {α β:Type*} [TopologicalSpace α] [Zero β] (f:α → β) : IsClosed (tsupport f) := isClosed_tsupport f
theorem nNN {α:Type*} [SeminormedAddCommGroup α] (a:α) : 0 ≤ ‖a‖ := norm_nonneg a
theorem iCA {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ:Measure α} {f g:α → E} (h:f =ᵐ[μ] g) : ∫ a,f a ∂μ = ∫ a,g a ∂μ := integral_congr_ae h
theorem sICF {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ:Measure α} {s:Set α} (hs:MeasurableSet s) {f g:α → E} (h:Set.EqOn f g s) : ∫ a in s,f a ∂μ = ∫ a in s,g a ∂μ := setIntegral_congr_fun hs h
theorem iFS {α E ι:Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ:Measure α} (s:Finset ι) {f:ι → α → E} (h:∀ i ∈ s,Integrable (f i) μ) : Integrable (fun a => ∑ i ∈ s,f i a) μ := integrable_finsetSum s h
theorem mpAR {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ:Measure E) [μ.IsAddHaarMeasure] (g:E) : MeasurePreserving (fun x => x + g) μ μ := measurePreserving_add_right μ g
section DensityCore
open Filter
open scoped Topology
def p0 (Ω:Set (E n)) (q:ℕ) (z:formDomain Ω q):Prop :=
 ∃ C:ℝ,graphForm Ω q z ∈ closure
   (graphForm Ω q '' {s:formDomain Ω q | s ∈ smoothSpace Ω q ∧ ‖s‖ ≤ C})
theorem p0.of_seq {q:ℕ} {z:formDomain Ω q} {s:ℕ → formDomain Ω q} {C:ℝ}
   (hs:∀ m,s m ∈ smoothSpace Ω q) (hb:∀ m,‖s m‖ ≤ C)
   (ht:Tendsto (fun m=>graphForm Ω q (s m)) atTop (𝓝 (graphForm Ω q z))) :
   p0 Ω q z :=
 ⟨C,mem_closure_of_tendsto ht (evA fun m=>⟨s m,⟨hs m,hb m⟩,rfl⟩)⟩
theorem p0.zero (q:ℕ):p0 Ω q 0 :=
 ⟨0,subset_closure ⟨0,⟨Submodule.zero_mem _,by simp⟩,rfl⟩⟩
theorem p0.add {q:ℕ} {z₁ z₂:formDomain Ω q}
   (h₁:p0 Ω q z₁) (h₂:p0 Ω q z₂):p0 Ω q (z₁ + z₂):=by
 obtain ⟨C₁,hC₁⟩:=h₁
 obtain ⟨C₂,hC₂⟩:=h₂
 refine ⟨C₁ + C₂,?_⟩
 rw [map_add]
 let S₁:=graphForm Ω q '' {s:formDomain Ω q | s ∈ smoothSpace Ω q ∧ ‖s‖ ≤ C₁}
 let S₂:=graphForm Ω q '' {s:formDomain Ω q | s ∈ smoothSpace Ω q ∧ ‖s‖ ≤ C₂}
 let S:=graphForm Ω q '' {s:formDomain Ω q | s ∈ smoothSpace Ω q ∧ ‖s‖ ≤ C₁ + C₂}
 have hmem:(graphForm Ω q z₁,graphForm Ω q z₂) ∈ closure (S₁ ×ˢ S₂):=by
   rw [closure_prod_eq]; exact ⟨hC₁,hC₂⟩
 have hsub:(fun p:H Ω × H Ω=>p.1+p.2) '' (S₁ ×ˢ S₂) ⊆ S:=by
   rintro _ ⟨⟨_,_⟩,⟨⟨s₁,⟨hs₁,hn₁⟩,rfl⟩,⟨s₂,⟨hs₂,hn₂⟩,rfl⟩⟩,rfl⟩
   exact ⟨s₁ + s₂,⟨Submodule.add_mem _ hs₁ hs₂,(norm_add_le _ _).trans (add_le_add hn₁ hn₂)⟩,
     map_add (graphForm Ω q) s₁ s₂⟩
 exact closure_mono hsub
   (image_closure_subset_closure_image continuous_add ⟨_,hmem,rfl⟩)
theorem p0.sum {ι:Type} (I:Finset ι) {q:ℕ} {f:ι → formDomain Ω q}
   (h:∀ i ∈ I,p0 Ω q (f i)):p0 Ω q (∑ i ∈ I,f i):=by
 classical
 induction I using Finset.induction_on with
 | empty=>simpa using p0.zero (Ω:=Ω) q
 | insert a s ha ih =>
   rw [Finset.sum_insert ha]
   exact (h a (Finset.mem_insert_self a s)).add
     (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))
theorem p1 {ι:Type} (I:Finset ι) (f:ι → ScalarL2 Ω) :
   (⇑(∑ i ∈ I,f i):E n → ℂ) =ᵐ[volume.restrict Ω] fun y=>∑ i ∈ I,f i y:=by
 classical
 induction I using Finset.induction_on with
 | empty =>
   rw [Finset.sum_empty]
   exact (Lp.coeFn_zero ℂ 2 (volume.restrict Ω)).trans (evA fun _=>by simp)
 | insert a s ha ih =>
   rw [Finset.sum_insert ha]
   have hadd:=Lp.coeFn_add (f a) (∑ i ∈ s,f i)
   filter_upwards [hadd,ih] with y hy1 hy2
   simp only [Pi.add_apply,Finset.sum_insert ha,hy1,hy2]
theorem p2 {r:E n → ℝ} (hr:Definer Ω r) (hb:Bornology.IsBounded Ω)
   {q:ℕ} (hq:1 ≤ q) {u:Form n} (hs:Smooth u) (hu:homogeneous u q)
   (hn:NormalBound Ω r u) :
   ∃ s:formDomain Ω q,s ∈ smoothSpace Ω q ∧ Rep (graphForm Ω q s) u ∧
     Rep s.val.ofLp.2.ofLp.1 (fun L y=>∑ i ∈ L,orderSign L i*dbarCoeff i (u (L.erase i)) y) ∧
     Rep s.val.ofLp.2.ofLp.2 (fun K y => -conj (coDiv u K y)):=by
 have hsq:squareIntegrableForm Ω q u :=
   ⟨fun J=>(hs J).1.continuous.memLp_of_hasCompactSupport (hs J).2,
     fun J hj=>evA fun y=>by simp [hu J hj]⟩
 let x:H Ω:=pack Ω u
 have hx:Rep x u:=rep_pack hsq
 have hdx:Degree q x:=(hx.degree q).mp hsq
 let d:H Ω:=exterior (derivForm Ω hs)
 have hd:Maximal q x d :=
   exterior_maximal hr.openSet hdx fun L=>smooth_grad (hs L).1 (hs L).2 (hx L)
 have hco (K:Idx n):MemLp (fun y => -conj (coDiv u K y)) 2 (volume.restrict Ω):=by
   have hreg:=slice_regular hs K
   have hc:Continuous (fun y => -conj (coDiv u K y)) :=
     (Complex.conjCLE.continuous.comp hreg.div.continuous).neg
   exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
     (integral_bounded hb (hc.norm.pow 2))
 let a:H Ω:=WithLp.toLp 2 fun K=>(hco K).toLp _
 have ha_rep:Rep a (fun K y => -conj (coDiv u K y)):=fun K=>(hco K).coeFn_toLp
 have ha_deg:Degree (q - 1) a:=by
   intro K hk
   apply Lp.ext
   have hz:(fun y => -conj (coDiv u K y)) =ᵐ[volume.restrict Ω] (0:E n → ℂ):=by
     refine evA fun y=>?_
     have hslice (i:Fin n):slice u K i=0:=by
       unfold slice
       split
       · rfl
       · rename_i hi
         have hcard:(insert i K).card ≠ q:=by
           rw [Finset.card_insert_of_notMem hi]; omega
         rw [hu _ hcard,smul_zero]
     simp [coDiv,rowDiv,hslice,dbarCoeff]
   exact (ha_rep K).trans (hz.trans (Lp.coeFn_zero _ _ _).symm)
 have ha:Adjoint q x a:=by
   refine ((hx.adjoint ha_rep q).mp ⟨hsq,(ha_rep.degree (q - 1)).mpr ha_deg,fun v w hw=>?_⟩)
   have he:=green_maximal hr hb hs (by rwa [Nat.sub_add_cancel hq]) hn hw
   rw [he,pairing,← sum_neg_distrib]
   refine fSC fun K _=>?_
   rw [← integral_neg]
   refine iCA (evA fun y=>?_)
   simp [mul_neg]
 let s:formDomain Ω q:=⟨WithLp.toLp 2 (x,WithLp.toLp 2 (d,a)),⟨hd,ha⟩⟩
 refine ⟨s,⟨u,hx,hs⟩,hx,?_,ha_rep⟩
 intro L
 change (exterior (derivForm Ω hs) L:ScalarL2 Ω) =ᵐ[volume.restrict Ω] _
 rw [exterior_apply]
 have hsum:=p1 L (fun i=>orderSign L i • derivForm Ω hs i (L.erase i))
 refine hsum.trans ?_
 have hterm:∀ i ∈ L,(fun y=>(orderSign L i • derivForm Ω hs i (L.erase i)) y) =ᵐ[volume.restrict Ω]
     fun y=>orderSign L i*dbarCoeff i (u (L.erase i)) y:=fun i _ =>
   (Lp.coeFn_smul _ _).trans ((deriv_rep hs i (L.erase i)).mono fun y hy=>by simp [hy])
 have hall:∀ᵐ y ∂volume.restrict Ω,∀ i ∈ L,
     (orderSign L i • derivForm Ω hs i (L.erase i)) y=orderSign L i*dbarCoeff i (u (L.erase i)) y :=
   (ae_ball_iff L.countable_toSet).mpr hterm
 filter_upwards [hall] with y hy
 exact fSC hy
theorem p3 (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) {f:E n → ℂ} (hf:Continuous f)
   (x:ScalarL2 Ω):MemLp (fun y=>f y*x y) 2 (volume.restrict Ω):=by
 obtain ⟨C,hC⟩:=hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
 refine (Lp.memLp x).of_le_mul (c:=C) (hf.aestronglyMeasurable.mul
   (Lp.memLp x).aestronglyMeasurable) ?_
 filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
 rw [norm_mul]
 exact mul_le_mul_of_nonneg_right (hC y (subset_closure hy)) (nNN _)
def mulC (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) {f:E n → ℂ} (hf:Continuous f)
   (u:H Ω):H Ω :=
 WithLp.toLp 2 fun J=>(p3 ho hb hf (u J)).toLp _
theorem p4 (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) {f:E n → ℂ} (hf:Continuous f)
   (u:H Ω) (J:Idx n) :
   mulC ho hb hf u J =ᵐ[volume.restrict Ω] fun y=>f y*u J y :=
 (p3 ho hb hf (u J)).coeFn_toLp
theorem p5 (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) {f:E n → ℂ} (hf:Continuous f)
   {q:ℕ} {u:H Ω} (hu:Degree q u):Degree q (mulC ho hb hf u):=by
 intro J hj
 apply Lp.ext
 have he:=p4 ho hb hf u J
 rw [hu J hj] at he
 filter_upwards [he,Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with y hy hz
 rw [hy,hz,Pi.zero_apply,mul_zero]
end DensityCore

section MulDomain
open Filter
open scoped Topology
theorem p6 (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) {f:E n → ℂ} (hf:Continuous f)
   (u:H Ω) (J:Idx n) {φ:E n → ℂ} (hc:ContDiff ℝ ∞ φ) (hs:HasCompactSupport φ) :
   test Ω φ (mulC ho hb hf u J)=test Ω (fun y=>f y * φ y) (u J):=by
 have hmem:MemLp (fun y=>f y * φ y) 2 (volume.restrict Ω) :=
   (hf.mul hc.continuous).memLp_of_hasCompactSupport (HasCompactSupport.mul_left hs)
 rw [test_apply (hc.continuous.memLp_of_hasCompactSupport hs) (p4 ho hb hf u J),
   test_apply hmem EventuallyEq.rfl]
 simp only [mul_assoc,mul_left_comm]
theorem p7 (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) {χ:E n → ℂ}
   (hχ:ContDiff ℝ ∞ χ) {q:ℕ} {u d:H Ω} (hd:Maximal q u d) :
   Maximal q (mulC ho hb hχ.continuous u)
     (mulC ho hb hχ.continuous d +
       ∑ i:Fin n,raise i (mulC ho hb (smooth_B hχ i).continuous u)):=by
 refine ⟨p5 ho hb hχ.continuous hd.1,?_,?_⟩
 · intro L hl
   rw [PiLp.add_apply,p5 ho hb hχ.continuous hd.2.1 L hl,zero_add,
     WithLp.ofLp_sum,Finset.sum_apply]
   apply sum_eq_zero
   intro i _
   rw [raise_apply]
   split
   · rename_i hi
     have hcard:(L.erase i).card ≠ q:=by
       rw [Finset.card_erase_of_mem hi]
       have:=Finset.card_pos.mpr ⟨i,hi⟩
       omega
     rw [p5 ho hb (smooth_B hχ i).continuous hd.1 _ hcard,smul_zero]
   · rfl
 · intro L hl φ hc hs hφ
   have h1:=hd.2.2 L hl (fun y=>χ y * φ y) (hχ.mul hc) (HasCompactSupport.mul_left hs)
     (tsupport_mul_subset_right.trans hφ)
   rw [← p6 ho hb hχ.continuous d L hc hs] at h1
   change test Ω φ (mulC ho hb hχ.continuous d L +
     (∑ i:Fin n,raise i (mulC ho hb (smooth_B hχ i).continuous u)) L) = _
   rw [map_add,WithLp.ofLp_sum,Finset.sum_apply,map_sum,h1,rhs_sum,rhs_sum]
   have hsum:(∑ i:Fin n,test Ω φ (raise i (mulC ho hb (smooth_B hχ i).continuous u) L)) =
       ∑ i ∈ L,orderSign L i*test Ω (fun y=>dbarCoeff i χ y * φ y) (u (L.erase i)):=by
     have he (i:Fin n):test Ω φ (raise i (mulC ho hb (smooth_B hχ i).continuous u) L) =
         if i ∈ L then orderSign L i *
           test Ω (fun y=>dbarCoeff i χ y * φ y) (u (L.erase i)) else 0:=by
       rw [raise_apply]
       split
       · rw [map_smul,smul_eq_mul,p6 ho hb (smooth_B hχ i).continuous u _ hc hs]
       · rw [map_zero]
     simp_rw [he,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
   rw [hsum]
   have hneg (A B:ℂ) : -A+B=-(A - B):=by ring
   rw [hneg,neg_inj]
   have hterm (i:Fin n) :
       test Ω (dbarCoeff i (fun y=>χ y * φ y)) (u (L.erase i)) -
         test Ω (fun y=>dbarCoeff i χ y * φ y) (u (L.erase i)) =
       test Ω (dbarCoeff i φ) (mulC ho hb hχ.continuous u (L.erase i)):=by
     rw [p6 ho hb hχ.continuous u (L.erase i) (smooth_B hc i)
       (hs.mono' fun z hz=>by
         by_contra hn; exact hz (by simp [dbarCoeff,fdNT hn]))]
     have ha:MemLp (fun y=>dbarCoeff i χ y * φ y) 2 (volume.restrict Ω) :=
       ((smooth_B hχ i).continuous.mul hc.continuous).memLp_of_hasCompactSupport
         (HasCompactSupport.mul_left hs)
     have hb':MemLp (fun y=>χ y*dbarCoeff i φ y) 2 (volume.restrict Ω) :=
       (hχ.continuous.mul (smooth_B hc i).continuous).memLp_of_hasCompactSupport
         (HasCompactSupport.mul_left (hs.mono' fun z hz=>by
           by_contra hn; exact hz (by simp [dbarCoeff,fdNT hn])))
     have hmul:MemLp (dbarCoeff i (fun y=>χ y * φ y)) 2 (volume.restrict Ω) :=
       test_deriv Ω (hχ.mul hc) (HasCompactSupport.mul_left hs) i
     rw [test_apply hmul EventuallyEq.rfl,test_apply ha EventuallyEq.rfl,
       test_apply hb' EventuallyEq.rfl]
     simp_rw [B_mul hχ hc i,mul_add]
     have hia:Integrable (fun z=>u (L.erase i) z*(dbarCoeff i χ z * φ z)) (volume.restrict Ω) :=
       (Lp.memLp (u (L.erase i))).integrable_mul ha
     have hib:Integrable (fun z=>u (L.erase i) z*(χ z*dbarCoeff i φ z)) (volume.restrict Ω) :=
       (Lp.memLp (u (L.erase i))).integrable_mul hb'
     rw [integral_add hia hib,add_sub_cancel_left]
   rw [← sum_sub_distrib]
   refine fSC fun i _=>?_
   rw [← mul_sub,hterm]
theorem p8 (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) {χ:E n → ℝ}
   (hχ:Continuous χ) (u v:H Ω) :
   ⟪mulC ho hb (Complex.ofRealCLM.continuous.comp hχ) u,v⟫_ℂ =
     ⟪u,mulC ho hb (Complex.ofRealCLM.continuous.comp hχ) v⟫_ℂ:=by
 rw [PiLp.inner_apply,PiLp.inner_apply]
 refine fSC fun J _=>?_
 rw [L2.inner_def,L2.inner_def]
 apply iCA
 filter_upwards [p4 ho hb (Complex.ofRealCLM.continuous.comp hχ) u J,
   p4 ho hb (Complex.ofRealCLM.continuous.comp hχ) v J] with y hu hv
 rw [RCLike.inner_apply,RCLike.inner_apply,hu,hv]
 simp only [Function.comp_apply,Complex.ofRealCLM_apply,map_mul,Complex.conj_ofReal]
 ring
theorem p9 (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) {f:E n → ℂ}
   (hf:Continuous f) (u v:H Ω) :
   ⟪mulC ho hb hf u,v⟫_ℂ = ⟪u,mulC ho hb (Complex.conjCLE.continuous.comp hf) v⟫_ℂ:=by
 rw [PiLp.inner_apply,PiLp.inner_apply]
 refine fSC fun J _=>?_
 rw [L2.inner_def,L2.inner_def]
 apply iCA
 filter_upwards [p4 ho hb hf u J,
   p4 ho hb (Complex.conjCLE.continuous.comp hf) v J] with y hu hv
 rw [RCLike.inner_apply,RCLike.inner_apply,hu,hv]
 simp only [Function.comp_apply,Complex.conjCLE_apply,map_mul]
 ring
theorem p10 (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) {χ:E n → ℝ}
   (hχ:ContDiff ℝ ∞ χ) {q:ℕ} (hq:1 ≤ q) {u a:H Ω} (ha:Adjoint q u a) :
   Adjoint q (mulC ho hb (Complex.ofRealCLM.continuous.comp hχ.continuous) u)
     (mulC ho hb (Complex.ofRealCLM.continuous.comp hχ.continuous) a -
       ∑ i:Fin n,mulC ho hb (star_smooth (smooth_B (Complex.ofRealCLM.contDiff.comp hχ) i)).continuous
         (lower i u)):=by
 have hχc:ContDiff ℝ ∞ (Complex.ofRealCLM ∘ χ):=Complex.ofRealCLM.contDiff.comp hχ
 refine ⟨p5 ho hb hχc.continuous ha.1,?_,?_⟩
 · intro K hk
   rw [PiLp.sub_apply,p5 ho hb hχc.continuous ha.2.1 K hk,zero_sub,neg_eq_zero,
     WithLp.ofLp_sum,Finset.sum_apply]
   apply sum_eq_zero
   intro i _
   have hlow:Degree (q - 1) (lower i u):=by
     intro L hl
     rw [lower_apply]
     split
     · rfl
     · rename_i hi
       have hcard:(insert i L).card ≠ q:=by rw [Finset.card_insert_of_notMem hi]; omega
       rw [ha.1 _ hcard,smul_zero]
   exact p5 ho hb _ hlow K hk
 · intro v w hw
   have hm:=((rep_pack hw.1).maximal (rep_pack hw.2.1) (q - 1)).mp hw
   have hm':=p7 ho hb hχc hm
   have he:=ha.test hm'
   rw [inner_add_left,sum_inner,p8 ho hb hχ.continuous,
     p8 ho hb hχ.continuous] at he
   rw [inner_sub_right,inner_sum,← he]
   have hterm (i:Fin n) :
       ⟪raise i (mulC ho hb (smooth_B hχc i).continuous (pack Ω v)),u⟫_ℂ =
         ⟪pack Ω v,mulC ho hb (star_smooth (smooth_B hχc i)).continuous (lower i u)⟫_ℂ:=by
     rw [raise_lower,p9 ho hb (smooth_B hχc i).continuous]
     rfl
   simp_rw [hterm]
   ring
def p11 (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) {χ:E n → ℝ}
   (hχ:ContDiff ℝ ∞ χ) {q:ℕ} (hq:1 ≤ q) (z:formDomain Ω q):formDomain Ω q :=
 let hχc:ContDiff ℝ ∞ (Complex.ofRealCLM ∘ χ):=Complex.ofRealCLM.contDiff.comp hχ
 ⟨WithLp.toLp 2 (mulC ho hb hχc.continuous z.val.ofLp.1,
   WithLp.toLp 2
     (mulC ho hb hχc.continuous z.val.ofLp.2.ofLp.1 +
         ∑ i:Fin n,raise i (mulC ho hb (smooth_B hχc i).continuous z.val.ofLp.1),
      mulC ho hb hχc.continuous z.val.ofLp.2.ofLp.2 -
         ∑ i:Fin n,mulC ho hb (star_smooth (smooth_B hχc i)).continuous
           (lower i z.val.ofLp.1))),
   ⟨p7 ho hb hχc z.property.1,p10 ho hb hχ hq z.property.2⟩⟩
theorem p12 (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) {ι:Type} (I:Finset ι)
   {χ:ι → E n → ℝ} (hχ:∀ i,ContDiff ℝ ∞ (χ i))
   (h1:∀ y ∈ Ω,∑ i ∈ I,χ i y=1) {q:ℕ} (hq:1 ≤ q) (z:formDomain Ω q) :
   (∑ i ∈ I,p11 ho hb (hχ i) hq z)=z:=by
 apply form_injective ho q
 rw [map_sum]
 apply PiLp.ext
 intro J
 rw [WithLp.ofLp_sum,Finset.sum_apply]
 apply Lp.ext
 have hsum:=p1 I
   (fun i=>(graphForm Ω q (p11 ho hb (hχ i) hq z)) J)
 refine hsum.trans ?_
 have hterm:∀ i ∈ I,
     (fun y=>(graphForm Ω q (p11 ho hb (hχ i) hq z) J) y)
     =ᵐ[volume.restrict Ω] fun y=>(χ i y:ℂ)*(graphForm Ω q z J) y:=fun i _ =>
   p4 ho hb (Complex.ofRealCLM.continuous.comp (hχ i).continuous) z.val.ofLp.1 J
 have hall:=(ae_ball_iff I.countable_toSet).mpr hterm
 filter_upwards [hall,ae_restrict_mem ho.measurableSet] with y hy hΩ
 rw [fSC hy,← sum_mul,← Complex.ofReal_sum,h1 y hΩ,
   Complex.ofReal_one,one_mul]
end MulDomain

section Mollify
open Filter
open scoped Topology
def p13 (F:Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]:ContDiffBump (0:F) :=
 ⟨1 / 2,1,by norm_num,by norm_num⟩
def moll (F:Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
   [MeasurableSpace F] [BorelSpace F] (ε:ℝ) (x:F):ℝ :=
 (ε ^ Module.finrank ℝ F)⁻¹ * (p13 F).normed (volume:Measure F) (ε⁻¹ • x)
section MollProps
variable {F:Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
 [MeasurableSpace F] [BorelSpace F]
theorem p14 (ε:ℝ):ContDiff ℝ ∞ (moll F ε) :=
 contDiff_const.mul (((p13 F).contDiff_normed (μ:=volume)).comp
   (contDiff_const.smul contDiff_id))
theorem p15 {ε:ℝ} (hε:0 < ε) (x:F):0 ≤ moll F ε x :=
 mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.le _))
   ((p13 F).nonneg_normed (μ:=volume) _)
theorem p16 (ε:ℝ) (x:F):moll F ε (-x)=moll F ε x:=by
 simp only [moll,smul_neg,(p13 F).normed_neg (μ:=volume)]
theorem p17 {ε:ℝ} (hε:0 < ε) :
   tsupport (moll F ε) ⊆ closedBall 0 ε:=by
 refine closure_minimal ?_ Metric.isClosed_closedBall
 intro x hx
 have h1:ε⁻¹ • x ∈ Function.support ((p13 F).normed (volume:Measure F)):=by
   intro h0; exact hx (by simp [moll,h0])
 rw [(p13 F).support_normed_eq (μ:=volume),Metric.mem_ball,dist_zero_right,
   norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hε] at h1
 rw [mem_closedBall,dist_zero_right]
 exact ((inv_mul_lt_iff₀ hε).mp h1).le.trans (by simp [p13])
theorem p18 {ε:ℝ} (hε:0 < ε):HasCompactSupport (moll F ε) :=
 (isCompact_closedBall (0:F) ε).of_isClosed_subset (icT _)
   (p17 hε)
theorem p19 {ε:ℝ} (hε:0 < ε):Integrable (moll F ε) (volume:Measure F) :=
 (p14 ε).continuous.integrable_of_hasCompactSupport (p18 hε)
theorem p20 {ε:ℝ} (hε:0 < ε):∫ x:F,moll F ε x=1:=by
 unfold moll
 rw [integral_const_mul,
   Measure.integral_comp_inv_smul_of_nonneg (volume:Measure F)
     ((p13 F).normed (volume:Measure F)) hε.le,
   smul_eq_mul,(p13 F).integral_normed (μ:=volume),mul_one,
   inv_mul_cancel₀ (pow_ne_zero _ hε.ne')]
theorem p21 {ε:ℝ} (hε:0 < ε) :
   (∫ x:F,‖x‖ * ‖fderiv ℝ (moll F ε) x‖) =
     ∫ u:F,‖u‖ * ‖fderiv ℝ ((p13 F).normed (volume:Measure F)) u‖ := by
 let φ:=(p13 F).normed (volume:Measure F)
 have hφ:ContDiff ℝ ∞ φ:=(p13 F).contDiff_normed
 have hder (x:F):‖x‖ * ‖fderiv ℝ (moll F ε) x‖ =
     (ε ^ Module.finrank ℝ F)⁻¹ * (‖ε⁻¹ • x‖ * ‖fderiv ℝ φ (ε⁻¹ • x)‖):=by
   let s:F →L[ℝ] F:=ε⁻¹ • ContinuousLinearMap.id ℝ F
   have hsx:s x = ε⁻¹ • x:=rfl
   have hcomp:fderiv ℝ (fun y=>φ (ε⁻¹ • y)) x=(fderiv ℝ φ (ε⁻¹ • x)).comp s:=by
     change fderiv ℝ (φ ∘ s) x = _
     rw [fderiv_comp x (hφ.differentiable (by simp) _) s.differentiableAt,s.fderiv,hsx]
   have hd1:DifferentiableAt ℝ (fun y=>φ (ε⁻¹ • y)) x :=
     (hφ.differentiable (by simp) _).comp x s.differentiableAt
   have hm:fderiv ℝ (moll F ε) x=(ε ^ Module.finrank ℝ F)⁻¹ • ((fderiv ℝ φ (ε⁻¹ • x)).comp s):=by
     change fderiv ℝ (fun y=>(ε ^ Module.finrank ℝ F)⁻¹ * (fun z=>φ (ε⁻¹ • z)) y) x = _
     rw [fderiv_const_mul (a:=fun z=>φ (ε⁻¹ • z)) hd1,hcomp]
   have hcs:(fderiv ℝ φ (ε⁻¹ • x)).comp s = ε⁻¹ • fderiv ℝ φ (ε⁻¹ • x):=by
     ext v; simp [s]
   rw [hm,hcs,norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_inv,
     abs_of_pos (pow_pos hε _),Real.norm_eq_abs,abs_inv,abs_of_pos hε]
   ring
 simp_rw [hder]
 rw [integral_const_mul,
   Measure.integral_comp_inv_smul_of_nonneg (volume:Measure F)
     (fun u:F=>‖u‖ * ‖fderiv ℝ φ u‖) hε.le,
   smul_eq_mul,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hε.ne'),one_mul]
end MollProps
section ShiftConv
variable {G F:Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
 [MeasurableSpace G] [BorelSpace G]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
 [MeasurableSpace F] [BorelSpace F]
def p22 (ι:G → F) (K:G → ℝ) (f:F → ℂ) (y:F):ℂ :=
 ∫ t:G,(K t:ℂ)*f (y - ι t)
theorem p23 {α:Type} [MeasurableSpace α] (μ:Measure α)
   {a b:α → ENNReal} (ha:AEMeasurable a μ) (hb:AEMeasurable b μ) :
   (∫⁻ x,a x*b x ∂μ) ^ 2 ≤ (∫⁻ x,a x ^ 2 ∂μ)*(∫⁻ x,b x ^ 2 ∂μ):=by
 have h:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two ha hb
 have h2:=pow_le_pow_left' h 2
 rw [mul_pow] at h2
 have hr (c:ENNReal):(c ^ (1 / (2:ℝ))) ^ (2:ℕ)=c:=by
   rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]; norm_num
 have h3:(∫⁻ x,(a*b) x ∂μ) ^ 2 ≤ (∫⁻ x,a x ^ 2 ∂μ)*(∫⁻ x,b x ^ 2 ∂μ):=by
   simpa only [ENNReal.rpow_two,hr] using h2
 simpa only [Pi.mul_apply] using h3
theorem p24 {K:G → ℝ} (hK0:∀ t,0 ≤ K t) (hKm:Measurable K)
   (hKi:Integrable K (volume:Measure G)) {g:G → ℂ} (hgm:Measurable g) :
   ‖∫ t:G,(K t:ℂ)*g t‖ₑ ^ 2 ≤
     ofReal (∫ t:G,K t) * ∫⁻ t:G,ofReal (K t)*‖g t‖ₑ ^ 2:=by
 have hIK:∫⁻ t:G,ofReal (K t)=ofReal (∫ t:G,K t) :=
   (ofReal_integral_eq_lintegral_ofReal hKi (evA hK0)).symm
 have hle1:‖∫ t:G,(K t:ℂ)*g t‖ₑ ≤ ∫⁻ t:G,ofReal (K t)*‖g t‖ₑ:=by
   refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
   refine lintegral_congr fun t=>?_
   rw [enorm_mul,show ‖(K t:ℂ)‖ₑ = ofReal (K t) by
     rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (hK0 t)]]
 have ha:Measurable fun t:G=>ofReal (Real.sqrt (K t)) :=
   ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hKm)
 have hb:Measurable fun t:G=>ofReal (Real.sqrt (K t))*‖g t‖ₑ :=
   ha.mul hgm.enorm
 have hcs:=p23 (volume:Measure G) ha.aemeasurable hb.aemeasurable
 have hprod (t:G):ofReal (Real.sqrt (K t)) *
     (ofReal (Real.sqrt (K t))*‖g t‖ₑ)=ofReal (K t)*‖g t‖ₑ:=by
   rw [← mul_assoc,← ofReal_mul (Real.sqrt_nonneg _),Real.mul_self_sqrt (hK0 t)]
 have hasq (t:G):ofReal (Real.sqrt (K t)) ^ 2=ofReal (K t):=by
   rw [sq,← ofReal_mul (Real.sqrt_nonneg _),Real.mul_self_sqrt (hK0 t)]
 have hbsq (t:G):(ofReal (Real.sqrt (K t))*‖g t‖ₑ) ^ 2 =
     ofReal (K t)*‖g t‖ₑ ^ 2:=by
   rw [mul_pow,hasq]
 simp_rw [hprod,hasq,hbsq] at hcs
 rw [hIK] at hcs
 exact (pow_le_pow_left' hle1 2).trans hcs
theorem p25 (ι:G →L[ℝ] F) {K:G → ℝ} (hK0:∀ t,0 ≤ K t)
   (hKm:Measurable K) (hKi:Integrable K (volume:Measure G))
   {f:F → ℂ} (hfm:Measurable f) :
   (∫⁻ y:F,‖p22 ι K f y‖ₑ ^ 2) ≤
     ofReal ((∫ t:G,K t) ^ 2) * ∫⁻ y:F,‖f y‖ₑ ^ 2:=by
 have hIK:∫⁻ t:G,ofReal (K t)=ofReal (∫ t:G,K t) :=
   (ofReal_integral_eq_lintegral_ofReal hKi (evA hK0)).symm
 have hsq (y:F):=p24 hK0 hKm hKi
   (g:=fun t=>f (y - ι t)) (hfm.comp (measurable_const.sub ι.continuous.measurable))
 have hjoint:Measurable fun p:F × G=>ofReal (K p.2)*‖f (p.1 - ι p.2)‖ₑ ^ 2 :=
   (ENNReal.measurable_ofReal.comp (hKm.comp measurable_snd)).mul
     (((hfm.comp (measurable_fst.sub (ι.continuous.measurable.comp measurable_snd))).enorm).pow_const 2)
 calc ∫⁻ y:F,‖p22 ι K f y‖ₑ ^ 2
     ≤ ∫⁻ y:F,ofReal (∫ t:G,K t) *
         ∫⁻ t:G,ofReal (K t)*‖f (y - ι t)‖ₑ ^ 2:=lintegral_mono hsq
   _ = ofReal (∫ t:G,K t) *
         ∫⁻ y:F,∫⁻ t:G,ofReal (K t)*‖f (y - ι t)‖ₑ ^ 2 :=
       lintegral_const_mul _ (hjoint.lintegral_prod_right')
   _ = ofReal (∫ t:G,K t) *
         ∫⁻ t:G,∫⁻ y:F,ofReal (K t)*‖f (y - ι t)‖ₑ ^ 2:=by
       rw [lintegral_lintegral_swap hjoint.aemeasurable]
   _ = ofReal (∫ t:G,K t) *
         ∫⁻ t:G,ofReal (K t) * ∫⁻ y:F,‖f y‖ₑ ^ 2:=by
       congr 1; refine lintegral_congr fun t=>?_
       have hm:Measurable (fun y:F=>‖f (y - ι t)‖ₑ ^ 2) :=
         ((hfm.comp (measurable_id.sub measurable_const)).enorm).pow_const 2
       rw [lintegral_const_mul _ hm,
         lintegral_sub_right_eq_self (fun y=>‖f y‖ₑ ^ 2) (ι t)]
   _ = ofReal ((∫ t:G,K t) ^ 2) * ∫⁻ y:F,‖f y‖ₑ ^ 2:=by
       have hm:Measurable (fun t:G=>ofReal (K t)) :=
         ENNReal.measurable_ofReal.comp hKm
       rw [lintegral_mul_const _ hm,hIK,← mul_assoc,
         ← ofReal_mul (integral_nonneg hK0),sq]
theorem p26 (ι:G →L[ℝ] F) {K:G → ℝ} (hK0:∀ t,0 ≤ K t)
   (hKm:Measurable K) (hKi:Integrable K (volume:Measure G))
   {f:F → ℂ} (hfm:Measurable f) (hf:MemLp f 2 (volume:Measure F)) :
   MemLp (p22 ι K f) 2 (volume:Measure F) ∧
     eLpNorm (p22 ι K f) 2 (volume:Measure F) ≤
       ofReal (∫ t:G,K t)*eLpNorm f 2 (volume:Measure F):=by
 have hsm:StronglyMeasurable (p22 ι K f):=by
   have hj:StronglyMeasurable fun p:F × G=>(K p.2:ℂ)*f (p.1 - ι p.2) :=
     ((Complex.continuous_ofReal.measurable.comp (hKm.comp measurable_snd)).stronglyMeasurable).mul
       ((hfm.comp (measurable_fst.sub (ι.continuous.measurable.comp measurable_snd))).stronglyMeasurable)
   exact hj.integral_prod_right
 have hbound:=p25 ι hK0 hKm hKi hfm
 have hle:eLpNorm (p22 ι K f) 2 (volume:Measure F) ≤
     ofReal (∫ t:G,K t)*eLpNorm f 2 (volume:Measure F):=by
   rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
     eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat,one_div,ENNReal.rpow_two]
   calc (∫⁻ y,‖p22 ι K f y‖ₑ ^ 2) ^ (2:ℝ)⁻¹
       ≤ (ofReal ((∫ t,K t) ^ 2) * ∫⁻ y,‖f y‖ₑ ^ 2) ^ (2:ℝ)⁻¹ :=
         ENNReal.rpow_le_rpow hbound (by norm_num)
     _ = ofReal ((∫ t,K t) ^ 2) ^ (2:ℝ)⁻¹ * (∫⁻ y,‖f y‖ₑ ^ 2) ^ (2:ℝ)⁻¹ :=
         ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
     _ = ofReal (∫ t,K t)*(∫⁻ y,‖f y‖ₑ ^ 2) ^ (2:ℝ)⁻¹:=by
         rw [sq,ofReal_mul (integral_nonneg hK0),← sq,← ENNReal.rpow_natCast,
           ← ENNReal.rpow_mul]; norm_num
 refine ⟨⟨hsm.aestronglyMeasurable,hle.trans_lt ?_⟩,hle⟩
 exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top
theorem p27 (ι:G →L[ℝ] F) {K:G → ℝ} (hK0:∀ t,0 ≤ K t)
   (hKm:Measurable K) (hKi:Integrable K (volume:Measure G))
   {f:F → ℂ} (hfm:Measurable f) (hf:MemLp f 2 (volume:Measure F)) :
   ∀ᵐ y:F,Integrable (fun t:G=>(K t:ℂ)*f (y - ι t)) (volume:Measure G):=by
 have hIK:∫⁻ t:G,ofReal (K t)=ofReal (∫ t:G,K t) :=
   (ofReal_integral_eq_lintegral_ofReal hKi (evA hK0)).symm
 have hjoint:Measurable fun p:F × G=>ofReal (K p.2)*‖f (p.1 - ι p.2)‖ₑ ^ 2 :=
   (ENNReal.measurable_ofReal.comp (hKm.comp measurable_snd)).mul
     (((hfm.comp (measurable_fst.sub (ι.continuous.measurable.comp measurable_snd))).enorm).pow_const 2)
 have hfin:(∫⁻ y:F,∫⁻ t:G,ofReal (K t)*‖f (y - ι t)‖ₑ ^ 2) < ⊤ := by
   rw [lintegral_lintegral_swap hjoint.aemeasurable]
   have heq:(∫⁻ t:G,∫⁻ y:F,ofReal (K t)*‖f (y - ι t)‖ₑ ^ 2) =
       ofReal (∫ t:G,K t) * ∫⁻ y:F,‖f y‖ₑ ^ 2:=by
     calc (∫⁻ t:G,∫⁻ y:F,ofReal (K t)*‖f (y - ι t)‖ₑ ^ 2)
         = ∫⁻ t:G,ofReal (K t) * ∫⁻ y:F,‖f y‖ₑ ^ 2:=by
           refine lintegral_congr fun t=>?_
           have hm:Measurable (fun y:F=>‖f (y - ι t)‖ₑ ^ 2) :=
             ((hfm.comp (measurable_id.sub measurable_const)).enorm).pow_const 2
           rw [lintegral_const_mul _ hm,
             lintegral_sub_right_eq_self (fun y=>‖f y‖ₑ ^ 2) (ι t)]
       _ = ofReal (∫ t:G,K t) * ∫⁻ y:F,‖f y‖ₑ ^ 2:=by
           have hm:Measurable (fun t:G=>ofReal (K t)) :=
             ENNReal.measurable_ofReal.comp hKm
           rw [lintegral_mul_const _ hm,hIK]
   rw [heq]
   have hf2:(∫⁻ y:F,‖f y‖ₑ ^ 2) < ⊤ := by
     have h:=hf.eLpNorm_lt_top
     rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h
     simp only [ENNReal.toReal_ofNat,one_div,ENNReal.rpow_two] at h
     exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp h
   exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf2
 filter_upwards [ae_lt_top hjoint.lintegral_prod_right' hfin.ne] with y hy
 refine ⟨((Complex.continuous_ofReal.measurable.comp hKm).mul
   (hfm.comp (measurable_const.sub ι.continuous.measurable))).aestronglyMeasurable,?_⟩
 rw [hasFiniteIntegral_iff_enorm]
 have hsq:(∫⁻ t:G,‖(K t:ℂ)*f (y - ι t)‖ₑ) ^ 2 ≤
     ofReal (∫ t:G,K t) * ∫⁻ t:G,ofReal (K t)*‖f (y - ι t)‖ₑ ^ 2:=by
   have ha:Measurable fun t:G=>ofReal (Real.sqrt (K t)) :=
     ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hKm)
   have hb:Measurable fun t:G=>ofReal (Real.sqrt (K t))*‖f (y - ι t)‖ₑ :=
     ha.mul (hfm.comp (measurable_const.sub ι.continuous.measurable)).enorm
   have hcs:=p23 (volume:Measure G) ha.aemeasurable hb.aemeasurable
   have hprod (t:G):ofReal (Real.sqrt (K t)) *
       (ofReal (Real.sqrt (K t))*‖f (y - ι t)‖ₑ)=‖(K t:ℂ)*f (y - ι t)‖ₑ:=by
     rw [← mul_assoc,← ofReal_mul (Real.sqrt_nonneg _),Real.mul_self_sqrt (hK0 t),
       enorm_mul,show ‖(K t:ℂ)‖ₑ = ofReal (K t) by
         rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (hK0 t)]]
   have hasq (t:G):ofReal (Real.sqrt (K t)) ^ 2=ofReal (K t):=by
     rw [sq,← ofReal_mul (Real.sqrt_nonneg _),Real.mul_self_sqrt (hK0 t)]
   have hbsq (t:G):(ofReal (Real.sqrt (K t))*‖f (y - ι t)‖ₑ) ^ 2 =
       ofReal (K t)*‖f (y - ι t)‖ₑ ^ 2:=by
     rw [mul_pow,hasq]
   simp_rw [hprod,hasq,hbsq] at hcs
   rwa [hIK] at hcs
 by_contra htop
 rw [not_lt,top_le_iff] at htop
 rw [htop] at hsq
 have htop2:(⊤ : ENNReal) ^ 2 = ⊤ := by simp
 rw [htop2,top_le_iff] at hsq
 exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hy).ne hsq
theorem p28 (ι:G →L[ℝ] F) {f:F → ℂ} (hfm:Measurable f)
   (hf:MemLp f 2 (volume:Measure F)) :
   Tendsto (fun ε:ℝ=>eLpNorm (fun y=>p22 ι (moll G ε) f y - f y) 2 (volume:Measure F))
     (𝓝[>] 0) (𝓝 0):=by
 have hcont:Continuous (fun t:G =>
     Lp.compMeasurePreserving (fun y:F=>y - ι t) (measurePreserving_sub_right volume (ι t))
       (hf.toLp f)):=by
   let g:G → C(F,F):=fun t=>⟨fun y=>y - ι t,continuous_id.sub continuous_const⟩
   have hg:Continuous g:=ContinuousMap.continuous_of_continuous_uncurry _
     (continuous_snd.sub (ι.continuous.comp continuous_fst))
   exact continuous_const.compMeasurePreservingLp hg
     (fun t=>measurePreserving_sub_right volume (ι t)) (by norm_num)
 have h0:Tendsto (fun t:G =>
     ‖Lp.compMeasurePreserving (fun y:F=>y - ι t) (measurePreserving_sub_right volume (ι t))
       (hf.toLp f) - hf.toLp f‖) (𝓝 0) (𝓝 0):=by
   have h1:=(hcont.sub (continuous_const (y:=hf.toLp f))).norm.continuousAt (x:=0)
   have hzero:Lp.compMeasurePreserving (fun y:F=>y - ι 0)
       (measurePreserving_sub_right volume (ι 0)) (hf.toLp f)=hf.toLp f:=by
     apply Lp.ext
     refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
     exact evA fun y=>by simp
   have h1':=h1.tendsto
   simpa only [Pi.sub_apply,hzero,sub_self,norm_zero] using h1'
 rw [ENNReal.tendsto_nhds_zero]
 intro δ hδ
 rcases eq_or_ne δ ⊤ with rfl | hδtop
 · exact evA fun _=>le_top
 let r:ℝ:=δ.toReal
 have hr:0 < r:=ENNReal.toReal_pos hδ.ne' hδtop
 obtain ⟨η,hη,hball⟩:=Metric.mem_nhds_iff.mp (h0 (Metric.ball_mem_nhds 0 hr))
 filter_upwards [Ioo_mem_nhdsGT hη] with ε ⟨hε0,hεη⟩
 have hK0:=p15 (F:=G) hε0
 have hKm:=(p14 (F:=G) ε).continuous.measurable
 have hKi:=p19 (F:=G) hε0
 have hI1:=p20 (F:=G) hε0
 have hIK:∫⁻ t:G,ofReal (moll G ε t)=1:=by
   rw [← ofReal_integral_eq_lintegral_ofReal hKi (evA hK0),hI1,ENNReal.ofReal_one]
 have hjoint:Measurable fun p:F × G =>
     ofReal (moll G ε p.2)*‖f (p.1 - ι p.2) - f p.1‖ₑ ^ 2 :=
   (ENNReal.measurable_ofReal.comp (hKm.comp measurable_snd)).mul
     ((((hfm.comp (measurable_fst.sub (ι.continuous.measurable.comp measurable_snd))).sub
       (hfm.comp measurable_fst)).enorm).pow_const 2)
 have hle_ae:∀ᵐ y:F,‖p22 ι (moll G ε) f y - f y‖ₑ ^ 2 ≤
     ∫⁻ t:G,ofReal (moll G ε t)*‖f (y - ι t) - f y‖ₑ ^ 2:=by
   filter_upwards [p27 ι hK0 hKm hKi hfm hf] with y hy
   have hint:Integrable (fun t:G=>(moll G ε t:ℂ)*f y) (volume:Measure G) :=
     (Complex.ofRealCLM.integrable_comp hKi).mul_const (f y)
   have hf1:(∫ t:G,(moll G ε t:ℂ)*f y)=f y:=by
     rw [integral_mul_const,
       show (∫ t:G,(moll G ε t:ℂ))=((∫ t:G,moll G ε t:ℝ):ℂ) from
         Complex.ofRealCLM.integral_comp_comm hKi,hI1,Complex.ofReal_one,one_mul]
   have hdiff:p22 ι (moll G ε) f y - f y =
       ∫ t:G,(moll G ε t:ℂ)*(f (y - ι t) - f y):=by
     unfold p22
     conv_lhs=>rw [← hf1]
     rw [← integral_sub hy hint]
     exact iCA (evA fun t=>by ring)
   rw [hdiff]
   have hpt:=p24 hK0 hKm hKi (g:=fun t=>f (y - ι t) - f y)
     ((hfm.comp (measurable_const.sub ι.continuous.measurable)).sub measurable_const)
   rwa [hI1,ENNReal.ofReal_one,one_mul] at hpt
 have hstep:(∫⁻ y:F,‖p22 ι (moll G ε) f y - f y‖ₑ ^ 2) ≤ δ ^ 2:=by
   calc (∫⁻ y:F,‖p22 ι (moll G ε) f y - f y‖ₑ ^ 2)
       ≤ ∫⁻ y:F,∫⁻ t:G,ofReal (moll G ε t)*‖f (y - ι t) - f y‖ₑ ^ 2 :=
         lintegral_mono_ae hle_ae
     _ = ∫⁻ t:G,∫⁻ y:F,ofReal (moll G ε t)*‖f (y - ι t) - f y‖ₑ ^ 2 :=
         lintegral_lintegral_swap hjoint.aemeasurable
     _ ≤ ∫⁻ t:G,ofReal (moll G ε t) * δ ^ 2:=by
         refine lintegral_mono fun t=>?_
         have hm:Measurable (fun y:F=>‖f (y - ι t) - f y‖ₑ ^ 2) :=
           (((hfm.comp (measurable_id.sub measurable_const)).sub hfm).enorm).pow_const 2
         rw [lintegral_const_mul _ hm]
         by_cases ht:t ∈ closedBall (0:G) ε
         · refine mul_le_mul_of_nonneg_left ?_ bot_le
           have hball':t ∈ Metric.ball (0:G) η :=
             lt_of_le_of_lt (mem_closedBall.mp ht) hεη
           have hnorm:‖Lp.compMeasurePreserving (fun y:F=>y - ι t)
               (measurePreserving_sub_right volume (ι t)) (hf.toLp f) - hf.toLp f‖ < r:=by
             simpa [Metric.mem_ball,dist_zero_right] using hball hball'
           let gLp:=Lp.compMeasurePreserving (fun y:F=>y - ι t)
               (measurePreserving_sub_right volume (ι t)) (hf.toLp f) - hf.toLp f
           have hae:(⇑gLp:F → ℂ) =ᵐ[volume] fun y=>f (y - ι t) - f y:=by
             filter_upwards [Lp.coeFn_sub
               (Lp.compMeasurePreserving (fun y:F=>y - ι t)
                 (measurePreserving_sub_right volume (ι t)) (hf.toLp f)) (hf.toLp f),
               Lp.coeFn_compMeasurePreserving (hf.toLp f)
                 (measurePreserving_sub_right volume (ι t)),
               (measurePreserving_sub_right volume (ι t)).quasiMeasurePreserving.ae_eq_comp
                 hf.coeFn_toLp,hf.coeFn_toLp] with y h1 h2 h3 h4
             change (hf.toLp f) (y - ι t)=f (y - ι t) at h3
             rw [h1,Pi.sub_apply,h2,Function.comp_apply,h3,h4]
           have heLp:eLpNorm (fun y=>f (y - ι t) - f y) 2 (volume:Measure F) ≤ δ:=by
             rw [← eLpNorm_congr_ae hae,← ENNReal.ofReal_toReal hδtop]
             have hfin:eLpNorm (⇑gLp) 2 (volume:Measure F) ≠ ⊤ := (Lp.memLp gLp).eLpNorm_ne_top
             rw [← ENNReal.ofReal_toReal hfin]
             exact ENNReal.ofReal_le_ofReal (by simpa [Lp.norm_def,gLp] using hnorm.le)
           rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at heLp
           simp only [ENNReal.toReal_ofNat,one_div,ENNReal.rpow_two] at heLp
           have hsq':=pow_le_pow_left' heLp 2
           rwa [← ENNReal.rpow_natCast,← ENNReal.rpow_mul,show (2:ℝ)⁻¹ * (2:ℕ)=1 by norm_num,
             ENNReal.rpow_one] at hsq'
         · have h0t:moll G ε t=0 :=
             zNT fun hmem=>ht (p17 hε0 hmem)
           simp [h0t]
     _ = δ ^ 2:=by
         have hm:Measurable (fun t:G=>ofReal (moll G ε t)) :=
           ENNReal.measurable_ofReal.comp hKm
         rw [lintegral_mul_const _ hm,hIK,one_mul]
 rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
 simp only [ENNReal.toReal_ofNat,one_div,ENNReal.rpow_two]
 calc (∫⁻ y:F,‖p22 ι (moll G ε) f y - f y‖ₑ ^ 2) ^ (2:ℝ)⁻¹
     ≤ (δ ^ 2) ^ (2:ℝ)⁻¹:=ENNReal.rpow_le_rpow hstep (by norm_num)
   _ = δ:=by
       rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]; norm_num
end ShiftConv
end Mollify

section InteriorApprox
open Filter
open scoped Topology Convolution
theorem p29 {Ω:Set (E n)} (hm:MeasurableSet Ω) (w:H Ω) (J:Idx n) :
   (output Ω w J:E n → ℂ) =ᵐ[volume] Ω.indicator (⇑(w J)) :=
 extendOne_ae hm (w J)
theorem p30 {r:E n → ℝ} (hr:Definer Ω r)
   (_hb:Bornology.IsBounded Ω) {u:Form n} (hs:Smooth u) (ht:supportedIn u Ω) :
   NormalBound Ω r u:=by
 intro K
 let g:E n → ℂ:=advect (slice u K) (Complex.ofRealCLM ∘ r)
 let S:Set (E n) := ⋃ i:Fin n,tsupport (u (insert i K))
 have hS_comp:IsCompact S:=isCompact_iUnion fun i=>(hs (insert i K)).2
 have hS_sub:S ⊆ Ω:=iUnion_subset fun i=>ht (insert i K)
 have hg_zero:∀ y ∉ S,g y=0:=by
   intro y hy
   simp only [g,advect]
   apply sum_eq_zero
   intro i _
   have hi:y ∉ tsupport (u (insert i K)):=fun h=>hy (mem_iUnion.mpr ⟨i,h⟩)
   have h0:slice u K i y=0:=by
     unfold slice; split
     · rfl
     · simp [zNT hi]
   simp [h0]
 have hg_cont:Continuous g:=continuous_finsetSum _ fun i _ =>
   (star_smooth (slice_regular hs K i)).continuous.mul
     (smooth_B (Complex.ofRealCLM.contDiff.comp hr.smooth) i).continuous
 by_cases hne:S.Nonempty
 · obtain ⟨y₀,hy₀,hmin⟩:=hS_comp.exists_isMinOn hne hr.smooth.continuous.neg.continuousOn
   have hm:0 < -r y₀:=neg_pos.mpr ((hr.negative y₀).mp (hS_sub hy₀))
   obtain ⟨M,hM⟩:=hS_comp.exists_bound_of_continuousOn hg_cont.continuousOn
   let C:ℝ:=max M 0 / (-r y₀)
   refine ⟨C,div_nonneg (le_max_right _ _) hm.le,fun y hy=>?_⟩
   change ‖g y‖ ≤ C*(-r y)
   by_cases hyS:y ∈ S
   · have h1:‖g y‖ ≤ max M 0:=(hM y hyS).trans (le_max_left _ _)
     have h2 : -r y₀ ≤ -r y:=hmin hyS
     calc ‖g y‖ ≤ max M 0:=h1
       _ = C*(-r y₀):=by simp [C,div_mul_cancel₀ _ hm.ne']
       _ ≤ C*(-r y):=mul_le_mul_of_nonneg_left h2 (div_nonneg (le_max_right _ _) hm.le)
   · rw [hg_zero y hyS,norm_zero]
     exact mul_nonneg (div_nonneg (le_max_right _ _) hm.le)
       (neg_nonneg.mpr ((hr.negative y).mp hy).le)
 · refine ⟨0,le_rfl,fun y _=>?_⟩
   change ‖g y‖ ≤ 0*(-r y)
   have hyS:y ∉ S:=fun h=>hne ⟨y,h⟩
   rw [hg_zero y hyS,norm_zero,zero_mul]
abbrev p31:ℂ →L[ℝ] ℝ →L[ℝ] ℂ:=(ContinuousLinearMap.lsmul ℝ ℝ (E:=ℂ)).flip
def p32 (K:E n → ℝ) (f:E n → ℂ) (x:E n):ℂ :=
 ∫ y:E n,(K (x - y):ℂ)*f y
theorem p33 (K:E n → ℝ) (f:E n → ℂ) :
   p32 K f=convolution f K p31 volume:=by
 funext x
 simp only [p32,convolution_def,p31,ContinuousLinearMap.flip_apply,
   ContinuousLinearMap.lsmul_apply,Complex.real_smul]
theorem p34 (K:E n → ℝ) (f:E n → ℂ) (x:E n) :
   p32 K f x=p22 (ContinuousLinearMap.id ℝ (E n)) K f x:=by
 unfold p32 p22
 simpa using integral_sub_left_eq_self (fun t=>(K t:ℂ)*f (x - t)) volume x
theorem p35 {K:E n → ℝ} (hKcd:ContDiff ℝ ∞ K) (hKcs:HasCompactSupport K)
   {f:E n → ℂ} (hf:MemLp f 2 (volume:Measure (E n))) :
   ContDiff ℝ ∞ (p32 K f):=by
 rw [p33]
 exact hKcs.contDiff_convolution_right p31 (hf.locallyIntegrable (by norm_num)) hKcd
theorem p36 {K:E n → ℝ} (hKcd:ContDiff ℝ ∞ K) (hKcs:HasCompactSupport K)
   {f:E n → ℂ} (hf:MemLp f 2 (volume:Measure (E n))) (x v:E n) :
   fderiv ℝ (p32 K f) x v=∫ y:E n,(fderiv ℝ K (x - y) v:ℂ)*f y:=by
 have hfd:=hKcs.hasFDerivAt_convolution_right p31 (hf.locallyIntegrable (by norm_num))
   (hKcd.of_le (by simp)) x
 rw [p33,hfd.fderiv,convolution_def]
 have hint:Integrable (fun y:E n=>p31.precompR (E n) (f y) (fderiv ℝ K (x - y))) volume:=by
   have hcs':HasCompactSupport (fderiv ℝ K):=hKcs.fderiv ℝ
   exact hcs'.convolutionExists_right (p31.precompR (E n)) (hf.locallyIntegrable (by norm_num))
     (hKcd.continuous_fderiv (by simp)) x
 rw [ContinuousLinearMap.integral_apply hint v]
 refine iCA (evA fun y=>?_)
 simp [p31,Complex.real_smul]
theorem p37 {K:E n → ℝ} (hKcd:ContDiff ℝ ∞ K) (x w v:E n) :
   fderiv ℝ (fun z=>(K (x - z):ℂ)) w v=-(fderiv ℝ K (x - w) v:ℂ):=by
 have h1:HasFDerivAt (fun z=>x - z) (-ContinuousLinearMap.id ℝ (E n)) w:=by
   simpa using (hasFDerivAt_const x w).fun_sub (hasFDerivAt_id w)
 have h2:HasFDerivAt (fun z=>K (x - z))
     ((fderiv ℝ K (x - w)).comp (-ContinuousLinearMap.id ℝ (E n))) w :=
   (hKcd.differentiable (by simp) (x - w)).hasFDerivAt.comp w h1
 have h3:HasFDerivAt (fun z=>(K (x - z):ℂ))
     (Complex.ofRealCLM.comp ((fderiv ℝ K (x - w)).comp (-ContinuousLinearMap.id ℝ (E n)))) w :=
   Complex.ofRealCLM.hasFDerivAt.comp w h2
 rw [h3.fderiv]; simp
theorem p38 {K:E n → ℝ} (hKcd:ContDiff ℝ ∞ K) (hKcs:HasCompactSupport K)
   {f:E n → ℂ} (hf:MemLp f 2 (volume:Measure (E n))) (j:Fin n) (x:E n) :
   dbarCoeff j (p32 K f) x =
     -(∫ y:E n,f y*dbarCoeff j (fun w=>(K (x - w):ℂ)) y):=by
 have hint (v:E n):Integrable (fun y:E n=>(fderiv ℝ K (x - y) v:ℂ)*f y) volume:=by
   have hcs':HasCompactSupport (fun z=>fderiv ℝ K z v):=hKcs.fderiv_apply ℝ v
   have hce:=hcs'.convolutionExists_right p31 (hf.locallyIntegrable (by norm_num))
     ((hKcd.continuous_fderiv (by simp)).clm_apply continuous_const) x
   simpa [ConvolutionExistsAt,p31,Complex.real_smul] using hce
 rw [dbarCoeff,p36 hKcd hKcs hf,p36 hKcd hKcs hf,
   ← integral_const_mul,← integral_add (hint _) ((hint _).const_mul _),← integral_div,
   ← integral_neg]
 refine iCA (evA fun y=>?_)
 simp only [dbarCoeff,p37 hKcd]; ring
theorem p39 {K:E n → ℝ} (hKcd:ContDiff ℝ ∞ K) (hKcs:HasCompactSupport K)
   {f:E n → ℂ} (hf:MemLp f 2 (volume:Measure (E n))) (j:Fin n) (x:E n) :
   dz j (p32 K f) x =
     -(∫ y:E n,f y*conj (dbarCoeff j (fun w=>(K (x - w):ℂ)) y)):=by
 have hint (v:E n):Integrable (fun y:E n=>(fderiv ℝ K (x - y) v:ℂ)*f y) volume:=by
   have hcs':HasCompactSupport (fun z=>fderiv ℝ K z v):=hKcs.fderiv_apply ℝ v
   have hce:=hcs'.convolutionExists_right p31 (hf.locallyIntegrable (by norm_num))
     ((hKcd.continuous_fderiv (by simp)).clm_apply continuous_const) x
   simpa [ConvolutionExistsAt,p31,Complex.real_smul] using hce
 rw [dz_apply (p35 hKcd hKcs hf),p36 hKcd hKcs hf,
   p36 hKcd hKcs hf,← integral_const_mul,
   ← integral_sub (hint _) ((hint _).const_mul _),← integral_div,← integral_neg]
 refine iCA (evA fun y=>?_)
 simp only [dbarCoeff,p37 hKcd,map_div₀,map_add,map_mul,map_neg,
   Complex.conj_ofReal,Complex.conj_I,map_ofNat]
 ring
theorem p40 {Kset:Set (E n)} {ε:ℝ} (hε:0 < ε)
   {f:E n → ℂ} (hsupp:∀ᵐ y:E n,y ∉ Kset → f y=0)
   {x:E n} (hx:x ∉ cthickening ε Kset) :
   p32 (moll (E n) ε) f x=0:=by
 apply integral_eq_zero_of_ae
 filter_upwards [hsupp] with y hy
 by_cases hyK:y ∈ Kset
 · have hdist:ε < dist x y:=by
     have h1:ofReal ε < Metric.infEDist x Kset:=by
       rwa [mem_cthickening_iff,not_le] at hx
     have h2:ofReal ε < ofReal (dist x y) :=
       h1.trans_le ((Metric.infEDist_le_edist_of_mem hyK).trans_eq (edist_dist x y))
     by_contra hle; push Not at hle
     exact h2.not_ge (ENNReal.ofReal_le_ofReal hle)
   have h0:moll (E n) ε (x - y)=0:=by
     apply zNT
     intro hmem
     have hb':=p17 hε hmem
     rw [mem_closedBall,dist_zero_right,← dist_eq_norm] at hb'
     linarith
   simp [h0]
 · simp [hy hyK]
theorem p41 (ho:IsOpen Ω) {ε:ℝ} (hε:0 < ε)
   {v w:H Ω} {wm:Idx n → E n → ℂ}
   (hwm_ae:∀ J,(output Ω w J:E n → ℂ) =ᵐ[volume] wm J)
   (hwm_meas:∀ J,Measurable (wm J)) (hwm_lp:∀ J,MemLp (wm J) 2 volume)
   (hv_rep:Rep v (fun J=>p32 (moll (E n) ε) (wm J))):‖v‖ ^ 2 ≤ ‖w‖ ^ 2:=by
 rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
 refine sum_le_sum fun J _=>?_
 apply pow_le_pow_left₀ (nNN _)
 have h1:eLpNorm (⇑(v J)) 2 (volume.restrict Ω) ≤ eLpNorm (wm J) 2 volume:=by
   rw [eLpNorm_congr_ae (hv_rep J)]
   refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
   have hsc:=(p26 (ContinuousLinearMap.id ℝ (E n)) (p15 hε)
     (p14 ε).continuous.measurable (p19 hε) (hwm_meas J) (hwm_lp J)).2
   rw [p20 hε,ENNReal.ofReal_one,one_mul] at hsc
   exact (eLpNorm_congr_ae (evA fun x=>p34 _ (wm J) x)).trans_le hsc
 have h2:eLpNorm (wm J) 2 volume=eLpNorm (⇑(w J)) 2 (volume.restrict Ω):=by
   rw [← eLpNorm_congr_ae (hwm_ae J),eLpNorm_congr_ae (p29 ho.measurableSet w J),
     eLpNorm_indicator_eq_eLpNorm_restrict ho.measurableSet]
 rw [h2] at h1
 rw [Lp.norm_def,Lp.norm_def]
 exact toReal_mono (Lp.memLp (w J)).eLpNorm_ne_top h1
end InteriorApprox

section InteriorMain
open Filter
open scoped Topology
theorem p42 (ho:IsOpen Ω) {q:ℕ} {z:formDomain Ω q}
   {Kset:Set (E n)} {δ ε:ℝ} (hε0:0 < ε) (hε2:ε < δ / 2)
   (hthick:thickening δ Kset ⊆ Ω)
   {um dm:Idx n → E n → ℂ}
   (hum_ae:∀ J,(output Ω (graphForm Ω q z) J:E n → ℂ) =ᵐ[volume] um J)
   (hum_lp:∀ J,MemLp (um J) 2 volume)
   (hdm_ae:∀ L,(output Ω z.val.ofLp.2.ofLp.1 L:E n → ℂ) =ᵐ[volume] dm L)
   (hu_supp:∀ J,∀ᵐ y:E n,y ∉ Kset → um J y=0)
   (hd_supp:∀ L,∀ᵐ y:E n,y ∉ Kset → dm L y=0)
   (L:Idx n) (x:E n) :
   (∑ i ∈ L,orderSign L i*dbarCoeff i (p32 (moll (E n) ε) (um (L.erase i))) x) =
     p32 (moll (E n) ε) (dm L) x:=by
 let uε:Form n:=fun J=>p32 (moll (E n) ε) (um J)
 have hsupp_u (J:Idx n):tsupport (uε J) ⊆ cthickening ε Kset:=by
   refine closure_minimal ?_ Metric.isClosed_cthickening
   intro y hy
   by_contra hnot
   exact hy (p40 hε0 (hu_supp J) hnot)
 by_cases hL:L.card=q+1
 · by_cases hx:x ∈ cthickening ε Kset
   · let φ:E n → ℂ:=fun w=>(moll (E n) ε (x - w):ℂ)
     have hφ_cd:ContDiff ℝ ∞ φ :=
       Complex.ofRealCLM.contDiff.comp ((p14 ε).comp (contDiff_const.sub contDiff_id))
     have hφ_sub:tsupport φ ⊆ closedBall x ε:=by
       refine closure_minimal ?_ Metric.isClosed_closedBall
       intro w hw
       have h1:x - w ∈ tsupport (moll (E n) ε) :=
         subset_closure (fun h0=>hw (by simp [φ,h0]))
       have h2:=p17 hε0 h1
       rw [mem_closedBall,dist_zero_right,← dist_eq_norm,dist_comm] at h2
       exact h2
     have hφ_cs:HasCompactSupport φ :=
       (isCompact_closedBall x ε).of_isClosed_subset (icT _) hφ_sub
     have hφ_Ω:tsupport φ ⊆ Ω:=by
       refine hφ_sub.trans fun w hw=>hthick ?_
       have hle:Metric.infEDist x Kset ≤ ofReal ε:=mem_cthickening_iff.mp hx
       have htri:Metric.infEDist w Kset ≤ edist w x+Metric.infEDist x Kset :=
         Metric.infEDist_le_edist_add_infEDist
       have hwx:edist w x ≤ ofReal ε:=by
         rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (mem_closedBall.mp hw)
       have hlt:Metric.infEDist w Kset < ofReal δ :=
         calc Metric.infEDist w Kset ≤ ofReal ε + ofReal ε :=
               htri.trans (add_le_add hwx hle)
           _ = ofReal (ε + ε):=(ofReal_add hε0.le hε0.le).symm
           _ < ofReal δ:=ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
       rw [mem_thickening_iff]
       obtain ⟨z₀,hz₀,hdz⟩:=Metric.infEDist_lt_iff.mp hlt
       exact ⟨z₀,hz₀,(ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp (by rwa [← edist_dist])⟩
     have hmax:(∫ y in Ω,z.val.ofLp.2.ofLp.1 L y * φ y) =
         -(∑ k ∈ L,orderSign L k*test Ω (dbarCoeff k φ) (graphForm Ω q z (L.erase k))):=by
       have h:=z.property.1.2.2 L hL φ hφ_cd hφ_cs hφ_Ω
       rw [test_apply (hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cs) EventuallyEq.rfl,rhs_sum] at h
       exact h
     have hlhs:p32 (moll (E n) ε) (dm L) x=∫ y in Ω,z.val.ofLp.2.ofLp.1 L y * φ y:=by
       unfold p32
       have h1:(∫ y:E n,(moll (E n) ε (x - y):ℂ)*dm L y) =
           ∫ y:E n,Ω.indicator (⇑(z.val.ofLp.2.ofLp.1 L)) y * φ y:=by
         refine iCA ?_
         filter_upwards [hdm_ae L,p29 ho.measurableSet z.val.ofLp.2.ofLp.1 L] with y hy1 hy2
         rw [← hy1,hy2,mul_comm]
       rw [h1,← integral_indicator ho.measurableSet]
       refine iCA (evA fun y=>?_)
       by_cases hΩ:y ∈ Ω <;> simp [hΩ]
     rw [hlhs,hmax]
     simp_rw [p38 (p14 ε) (p18 hε0) (hum_lp _),
       mul_neg,sum_neg_distrib]
     congr 1
     refine fSC fun i _=>?_
     congr 1
     rw [test_apply (test_deriv Ω hφ_cd hφ_cs i) EventuallyEq.rfl]
     have h1:(∫ y:E n,um (L.erase i) y*dbarCoeff i φ y) =
         ∫ y:E n,Ω.indicator (⇑(graphForm Ω q z (L.erase i))) y*dbarCoeff i φ y:=by
       refine iCA ?_
       filter_upwards [hum_ae (L.erase i),
         p29 ho.measurableSet (graphForm Ω q z) (L.erase i)] with y hy1 hy2
       rw [← hy1,hy2]
     rw [h1,← integral_indicator ho.measurableSet]
     refine iCA (evA fun y=>?_)
     by_cases hΩ:y ∈ Ω <;> simp [hΩ]
   · have hlhs:(∑ i ∈ L,orderSign L i*dbarCoeff i (uε (L.erase i)) x)=0:=by
       apply sum_eq_zero
       intro i _
       have hx':x ∉ tsupport (uε (L.erase i)):=fun h=>hx (hsupp_u _ h)
       simp [dbarCoeff,fdNT hx']
     rw [hlhs,p40 hε0 (hd_supp L) hx]
 · have hlhs:(∑ i ∈ L,orderSign L i*dbarCoeff i (uε (L.erase i)) x)=0:=by
     apply sum_eq_zero
     intro i hi
     have hc:(L.erase i).card ≠ q:=by
       rw [Finset.card_erase_of_mem hi]; have:=Finset.card_pos.mpr ⟨i,hi⟩; omega
     have h0:uε (L.erase i)=0:=by
       funext y; apply integral_eq_zero_of_ae
       have hz0:output Ω (graphForm Ω q z) (L.erase i)=0:=by
         change extendOne Ω (z.val.ofLp.1 (L.erase i))=0
         have hd:z.val.ofLp.1 (L.erase i)=0:=z.property.1.1 _ hc
         rw [hd,map_zero]
       filter_upwards [hum_ae (L.erase i),Lp.coeFn_zero ℂ 2 (volume:Measure (E n))] with w hw1 hw2
       rw [← hw1,hz0,hw2,Pi.zero_apply,mul_zero]
     simp [h0,dbarCoeff]
   have hrhs:p32 (moll (E n) ε) (dm L) x=0:=by
     apply integral_eq_zero_of_ae
     have hz0:output Ω z.val.ofLp.2.ofLp.1 L=0:=by
       change extendOne Ω (z.val.ofLp.2.ofLp.1 L)=0
       have hd:z.val.ofLp.2.ofLp.1 L=0:=z.property.1.2.1 L hL
       rw [hd,map_zero]
     filter_upwards [hdm_ae L,Lp.coeFn_zero ℂ 2 (volume:Measure (E n))] with y hy1 hy2
     rw [← hy1,hz0,hy2,Pi.zero_apply,mul_zero]
   rw [hlhs,hrhs]
theorem p43 (ho:IsOpen Ω) {q:ℕ} {z:formDomain Ω q}
   {ε:ℝ} (hε0:0 < ε)
   {um am:Idx n → E n → ℂ}
   (hum_ae:∀ J,(output Ω (graphForm Ω q z) J:E n → ℂ) =ᵐ[volume] um J)
   (hum_lp:∀ J,MemLp (um J) 2 volume)
   (ham_ae:∀ K,(output Ω z.val.ofLp.2.ofLp.2 K:E n → ℂ) =ᵐ[volume] am K)
   (K:Idx n) (x:E n) :
   -conj (coDiv (fun J=>p32 (moll (E n) ε) (um J)) K x) =
     p32 (moll (E n) ε) (am K) x:=by
 let uε:Form n:=fun J=>p32 (moll (E n) ε) (um J)
 have hcd_u (J:Idx n):ContDiff ℝ ∞ (uε J) :=
   p35 (p14 ε) (p18 hε0) (hum_lp J)
 by_cases hK:K.card=q - 1
 · let φ:E n → ℂ:=fun w=>(moll (E n) ε (x - w):ℂ)
   have hφ_cd:ContDiff ℝ ∞ φ :=
     Complex.ofRealCLM.contDiff.comp ((p14 ε).comp (contDiff_const.sub contDiff_id))
   have hφ_sub:tsupport φ ⊆ closedBall x ε:=by
     refine closure_minimal ?_ Metric.isClosed_closedBall
     intro w hw
     have h1:x - w ∈ tsupport (moll (E n) ε):=subset_closure (fun h0=>hw (by simp [φ,h0]))
     have h2:=p17 hε0 h1
     rw [mem_closedBall,dist_zero_right,← dist_eq_norm,dist_comm] at h2
     exact h2
   have hφ_cs:HasCompactSupport φ :=
     (isCompact_closedBall x ε).of_isClosed_subset (icT _) hφ_sub
   have hφ_lp:MemLp φ 2 (volume.restrict Ω) :=
     hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cs
   have hgr:=(smooth_grad hφ_cd hφ_cs hφ_lp.coeFn_toLp).maximal K
   rw [hK] at hgr
   have hadj':(∑ i:Fin n,⟪(test_deriv Ω hφ_cd hφ_cs i).toLp _,
       lower i z.val.ofLp.1 K⟫_ℂ)=⟪hφ_lp.toLp φ,z.val.ofLp.2.ofLp.2 K⟫_ℂ:=by
     have hadj:=congrArg (starRingEnd ℂ) (z.property.2.test hgr)
     rw [inner_conj_symm,inner_conj_symm,wedge_inner,axis_right] at hadj
     have h2:=congrArg (starRingEnd ℂ) hadj
     simp only [map_sum,inner_conj_symm] at h2
     exact h2
   have hrhs:p32 (moll (E n) ε) (am K) x=⟪hφ_lp.toLp φ,z.val.ofLp.2.ofLp.2 K⟫_ℂ:=by
     rw [L2.inner_def]
     have h1:p32 (moll (E n) ε) (am K) x =
         ∫ y:E n,Ω.indicator (⇑(z.val.ofLp.2.ofLp.2 K)) y*conj (φ y):=by
       unfold p32
       refine iCA ?_
       filter_upwards [ham_ae K,p29 ho.measurableSet z.val.ofLp.2.ofLp.2 K] with y hy1 hy2
       rw [← hy1,hy2]; simp [φ,mul_comm]
     rw [h1,← integral_indicator ho.measurableSet]
     refine iCA ?_
     filter_upwards [(ae_restrict_iff' ho.measurableSet).mp hφ_lp.coeFn_toLp] with y hy
     by_cases hΩ:y ∈ Ω
     · simp only [indicator_of_mem hΩ,RCLike.inner_apply,hy hΩ]
     · simp [hΩ]
   rw [hrhs,← hadj']
   simp only [coDiv,rowDiv,map_sum,← sum_neg_distrib]
   refine fSC fun i _=>?_
   by_cases hi:i ∈ K
   · simp [slice,hi,dbarCoeff,lower_apply]
   · have hslice_eq:star (slice uε K i)=fun w=>orderSign K i*star (uε (insert i K)) w:=by
       funext w; simp [slice,hi,sign_conj]
     have hd1:dbarCoeff i (star (slice uε K i)) x =
         orderSign K i*dbarCoeff i (star (uε (insert i K))) x:=by
       rw [hslice_eq]
       have hcd2:ContDiff ℝ ∞ (star (uε (insert i K))):=star_smooth (hcd_u _)
       simp only [dbarCoeff,fderiv_const_mul (hcd2.differentiable (by simp) x),
         smul_apply,smul_eq_mul]; ring
     have hdz : -conj (dbarCoeff i (star (slice uε K i)) x) =
         orderSign K i * ∫ y:E n,um (insert i K) y*conj (dbarCoeff i φ y):=by
       rw [hd1,map_mul,sign_conj]
       change -(orderSign K i*dz i (uε (insert i K)) x) = _
       rw [p39 (p14 ε) (p18 hε0) (hum_lp _)]
       ring
     rw [hdz,lower_apply,if_neg hi,L2.inner_def]
     have hlow:(orderSign K i • z.val.ofLp.1 (insert i K):ScalarL2 Ω) =ᵐ[volume.restrict Ω]
         fun y=>orderSign K i*z.val.ofLp.1 (insert i K) y:=Lp.coeFn_smul _ _
     have hint_eq:(∫ y:E n,um (insert i K) y*conj (dbarCoeff i φ y)) =
         ∫ y in Ω,z.val.ofLp.1 (insert i K) y*conj (dbarCoeff i φ y):=by
       have h1:(∫ y:E n,um (insert i K) y*conj (dbarCoeff i φ y)) =
           ∫ y:E n,Ω.indicator (⇑(z.val.ofLp.1 (insert i K))) y*conj (dbarCoeff i φ y):=by
         refine iCA ?_
         filter_upwards [hum_ae (insert i K),
           p29 ho.measurableSet (graphForm Ω q z) (insert i K)] with y hy1 hy2
         rw [← hy1,hy2]
         rfl
       rw [h1,← integral_indicator ho.measurableSet]
       refine iCA (evA fun y=>?_)
       by_cases hΩ:y ∈ Ω <;> simp [hΩ]
     rw [hint_eq,← integral_const_mul]
     refine iCA ?_
     filter_upwards [hlow,(test_deriv Ω hφ_cd hφ_cs i).coeFn_toLp] with y hy1 hy2
     rw [RCLike.inner_apply,hy1,hy2]; ring
 · have hlhs : -conj (coDiv uε K x)=0:=by
     have hslice (i:Fin n):slice uε K i=0:=by
       unfold slice; split
       · rfl
       · rename_i hi
         have hc:(insert i K).card ≠ q:=by rw [Finset.card_insert_of_notMem hi]; omega
         have h0:uε (insert i K)=0:=by
           funext y; apply integral_eq_zero_of_ae
           have hz0:output Ω (graphForm Ω q z) (insert i K)=0:=by
             change extendOne Ω (z.val.ofLp.1 (insert i K))=0
             have hd:z.val.ofLp.1 (insert i K)=0:=z.property.1.1 _ hc
             rw [hd,map_zero]
           filter_upwards [hum_ae (insert i K),Lp.coeFn_zero ℂ 2 (volume:Measure (E n))] with w hw1 hw2
           rw [← hw1,hz0,hw2,Pi.zero_apply,mul_zero]
         rw [h0,smul_zero]
     simp [coDiv,rowDiv,hslice,dbarCoeff]
   have hrhs:p32 (moll (E n) ε) (am K) x=0:=by
     apply integral_eq_zero_of_ae
     have hz0:output Ω z.val.ofLp.2.ofLp.2 K=0:=by
       change extendOne Ω (z.val.ofLp.2.ofLp.2 K)=0
       have hd:z.val.ofLp.2.ofLp.2 K=0:=z.property.2.2.1 K hK
       rw [hd,map_zero]
     filter_upwards [ham_ae K,Lp.coeFn_zero ℂ 2 (volume:Measure (E n))] with y hy1 hy2
     rw [← hy1,hz0,hy2,Pi.zero_apply,mul_zero]
   rw [hlhs,hrhs]
theorem p44 {r:E n → ℝ} (hr:Definer Ω r) (hb:Bornology.IsBounded Ω)
   {q:ℕ} (hq:1 ≤ q) {Kset:Set (E n)} (hKcomp:IsCompact Kset) (hsub:Kset ⊆ Ω)
   (z:formDomain Ω q)
   (hu_s:∀ J,∀ᵐ y:E n,y ∉ Kset → output Ω (graphForm Ω q z) J y=0)
   (hd_s:∀ L,∀ᵐ y:E n,y ∉ Kset → output Ω z.val.ofLp.2.ofLp.1 L y=0) :
   p0 Ω q z:=by
 obtain ⟨δ,hδ,hthick⟩:=hKcomp.exists_thickening_subset_open hr.openSet hsub
 let um (J:Idx n):E n → ℂ:=(Lp.memLp (output Ω (graphForm Ω q z) J)).aestronglyMeasurable.mk _
 have hum_ae (J:Idx n):(output Ω (graphForm Ω q z) J:E n → ℂ) =ᵐ[volume] um J :=
   (Lp.memLp _).aestronglyMeasurable.ae_eq_mk
 have hum_meas (J:Idx n):Measurable (um J) :=
   (Lp.memLp _).aestronglyMeasurable.stronglyMeasurable_mk.measurable
 have hum_lp (J:Idx n):MemLp (um J) 2 volume:=(Lp.memLp _).ae_eq (hum_ae J)
 let dm (L:Idx n):E n → ℂ:=(Lp.memLp (output Ω z.val.ofLp.2.ofLp.1 L)).aestronglyMeasurable.mk _
 have hdm_ae (L:Idx n):(output Ω z.val.ofLp.2.ofLp.1 L:E n → ℂ) =ᵐ[volume] dm L :=
   (Lp.memLp _).aestronglyMeasurable.ae_eq_mk
 have hdm_meas (L:Idx n):Measurable (dm L) :=
   (Lp.memLp _).aestronglyMeasurable.stronglyMeasurable_mk.measurable
 have hdm_lp (L:Idx n):MemLp (dm L) 2 volume:=(Lp.memLp _).ae_eq (hdm_ae L)
 let am (K:Idx n):E n → ℂ:=(Lp.memLp (output Ω z.val.ofLp.2.ofLp.2 K)).aestronglyMeasurable.mk _
 have ham_ae (K:Idx n):(output Ω z.val.ofLp.2.ofLp.2 K:E n → ℂ) =ᵐ[volume] am K :=
   (Lp.memLp _).aestronglyMeasurable.ae_eq_mk
 have ham_meas (K:Idx n):Measurable (am K) :=
   (Lp.memLp _).aestronglyMeasurable.stronglyMeasurable_mk.measurable
 have ham_lp (K:Idx n):MemLp (am K) 2 volume:=(Lp.memLp _).ae_eq (ham_ae K)
 have hu_supp (J:Idx n):∀ᵐ y:E n,y ∉ Kset → um J y=0:=by
   filter_upwards [hum_ae J,hu_s J] with y h1 h2 hy; rw [← h1,h2 hy]
 have hd_supp (L:Idx n):∀ᵐ y:E n,y ∉ Kset → dm L y=0:=by
   filter_upwards [hdm_ae L,hd_s L] with y h1 h2 hy; rw [← h1,h2 hy]
 let εSeq:ℕ → ℝ:=fun m=>δ / (2*(m+2:ℝ))
 have hε_pos (m:ℕ):0 < εSeq m:=div_pos hδ (by positivity)
 have hε_lt (m:ℕ):εSeq m < δ / 2:=by
   unfold εSeq; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
   have:(1:ℝ) < (m+2:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) m]
   nlinarith
 have hε_tendsto:Tendsto εSeq atTop (𝓝[>] 0):=by
   refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
     (evA fun m=>hε_pos m)
   have h1:Tendsto (fun m:ℕ=>(2*((m:ℝ)+2))) atTop atTop :=
     (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
   simpa [εSeq,div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
 have hbuild (m:ℕ):∃ s:formDomain Ω q,s ∈ smoothSpace Ω q ∧ ‖s‖ ≤ ‖z‖ ∧
     Rep (graphForm Ω q s) (fun J=>p32 (moll (E n) (εSeq m)) (um J)):=by
   let ε:=εSeq m
   have hε0:0 < ε:=hε_pos m
   have hε2:ε < δ / 2:=hε_lt m
   let uε:Form n:=fun J=>p32 (moll (E n) ε) (um J)
   have hsupp_u (J:Idx n):tsupport (uε J) ⊆ cthickening ε Kset :=
     closure_minimal (fun x hx=>by
       by_contra hnot; exact hx (p40 hε0 (hu_supp J) hnot))
       Metric.isClosed_cthickening
   have hct_sub:cthickening ε Kset ⊆ Ω :=
     (cthickening_subset_thickening' hδ (by linarith) Kset).trans hthick
   have hs_u:Smooth uε:=fun J =>
     ⟨p35 (p14 ε) (p18 hε0) (hum_lp J),
       hKcomp.cthickening.of_isClosed_subset (icT _) (hsupp_u J)⟩
   have hhom_u:homogeneous uε q:=by
     intro J hj; funext x; apply integral_eq_zero_of_ae
     have hz0:output Ω (graphForm Ω q z) J=0:=by
       change extendOne Ω (z.val.ofLp.1 J)=0
       have hd:z.val.ofLp.1 J=0:=z.property.1.1 J hj
       rw [hd,map_zero]
     filter_upwards [hum_ae J,Lp.coeFn_zero ℂ 2 (volume:Measure (E n))] with y hy1 hy2
     rw [← hy1,hz0,hy2,Pi.zero_apply,mul_zero]
   obtain ⟨s,hs_mem,hs_u_rep,hs_d_rep,hs_a_rep⟩ :=
     p2 hr hb hq hs_u hhom_u
       (p30 hr hb hs_u fun J=>(hsupp_u J).trans hct_sub)
   have h1:=p41 hr.openSet hε0 hum_ae hum_meas hum_lp hs_u_rep
   have h2:=p41 hr.openSet hε0 hdm_ae hdm_meas hdm_lp
     (fun L=>(hs_d_rep L).trans (evA fun x =>
       p42 hr.openSet hε0 hε2 hthick hum_ae hum_lp hdm_ae hu_supp hd_supp L x))
   have h3:=p41 hr.openSet hε0 ham_ae ham_meas ham_lp
     (fun K=>(hs_a_rep K).trans (evA fun x =>
       p43 hr.openSet hε0 hum_ae hum_lp ham_ae K x))
   refine ⟨s,hs_mem,?_,hs_u_rep⟩
   apply le_of_sq_le_sq _ (nNN z)
   rw [formDomain_norm s,formDomain_norm z]
   exact add_le_add h1 (add_le_add h2 h3)
 choose s hs_mem hs_norm hs_rep using hbuild
 refine p0.of_seq hs_mem hs_norm ?_
 rw [tendsto_iff_norm_sub_tendsto_zero]
 have hsq:Tendsto (fun m=>‖graphForm Ω q (s m) - graphForm Ω q z‖ ^ 2) atTop (𝓝 0):=by
   simp_rw [PiLp.norm_sq_eq_of_L2]
   have h0:(0:ℝ)=∑ _J:Idx n,(0:ℝ):=by simp
   rw [h0]
   refine tendsto_finsetSum _ fun J _=>?_
   have hterm:Tendsto (fun m=>(eLpNorm (fun y=>p32 (moll (E n) (εSeq m)) (um J) y - um J y)
       2 volume).toReal ^ 2) atTop (𝓝 0):=by
     have ht:=(p28 (ContinuousLinearMap.id ℝ (E n)) (hum_meas J)
       (hum_lp J)).comp hε_tendsto
     have ht':Tendsto (fun m=>eLpNorm (fun y=>p32 (moll (E n) (εSeq m)) (um J) y - um J y)
         2 volume) atTop (𝓝 0) :=
       ht.congr fun m=>eLpNorm_congr_ae (evA fun y=>by simp [p34])
     have hreal:Tendsto (fun m=>(eLpNorm (fun y=>p32 (moll (E n) (εSeq m)) (um J) y - um J y)
         2 volume).toReal) atTop (𝓝 0):=by
       simpa [Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht'
     simpa using hreal.pow 2
   refine squeeze_zero (fun m=>sq_nonneg _) (fun m=>?_) hterm
   apply pow_le_pow_left₀ (nNN _)
   rw [Lp.norm_def]
   have hae:(⇑((graphForm Ω q (s m) - graphForm Ω q z) J):E n → ℂ) =ᵐ[volume.restrict Ω]
       fun y=>p32 (moll (E n) (εSeq m)) (um J) y - um J y:=by
     have hrest:(output Ω (graphForm Ω q z) J:E n → ℂ) =ᵐ[volume.restrict Ω] um J :=
       ae_restrict_of_ae (hum_ae J)
     filter_upwards [Lp.coeFn_sub (graphForm Ω q (s m) J) (graphForm Ω q z J),
       hs_rep m J,output_rep hr.openSet.measurableSet (graphForm Ω q z) J,hrest] with y h1 h2 h3 h4
     change (graphForm Ω q (s m) J - graphForm Ω q z J) y = _
     rw [h1,Pi.sub_apply,h2,h3,h4]
   have hle:eLpNorm (⇑((graphForm Ω q (s m) - graphForm Ω q z) J)) 2 (volume.restrict Ω) ≤
       eLpNorm (fun y=>p32 (moll (E n) (εSeq m)) (um J) y - um J y) 2 volume:=by
     rw [eLpNorm_congr_ae hae]; exact eLpNorm_mono_measure _ Measure.restrict_le_self
   have hfin:eLpNorm (fun y=>p32 (moll (E n) (εSeq m)) (um J) y - um J y) 2 volume ≠ ⊤ := by
     have h1:=(p26 (ContinuousLinearMap.id ℝ (E n)) (p15 (hε_pos m))
       (p14 (εSeq m)).continuous.measurable (p19 (hε_pos m))
       (hum_meas J) (hum_lp J)).1
     exact ((h1.ae_eq (evA fun x=>(p34 _ (um J) x).symm)).sub
       (hum_lp J)).eLpNorm_ne_top
   exact toReal_mono hfin hle
 have hsqrt:Tendsto (fun m => √(‖graphForm Ω q (s m) - graphForm Ω q z‖ ^ 2)) atTop (𝓝 √0) :=
   (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.comp hsq
 have hsq_eq:∀ m, √(‖graphForm Ω q (s m) - graphForm Ω q z‖ ^ 2) =
     ‖graphForm Ω q (s m) - graphForm Ω q z‖ := fun m=>Real.sqrt_sq (nNN _)
 simpa [hsq_eq] using hsqrt
theorem p45 (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
   {q:ℕ} (hq:1 ≤ q) {χ:E n → ℝ} (hχ:ContDiff ℝ ∞ χ) (z₀:formDomain Ω q) (J:Idx n) :
   ∀ᵐ y:E n,y ∉ tsupport χ →
     output Ω (graphForm Ω q (p11 ho hb hχ hq z₀)) J y=0:=by
 have hm:=(ae_restrict_iff' ho.measurableSet).mp
   (p4 ho hb (Complex.ofRealCLM.continuous.comp hχ.continuous) z₀.val.ofLp.1 J)
 filter_upwards [p29 ho.measurableSet (graphForm Ω q (p11 ho hb hχ hq z₀)) J,hm]
   with y h1 h2 hy
 rw [h1]
 by_cases hΩ:y ∈ Ω
 · rw [indicator_of_mem hΩ]
   have h2':(graphForm Ω q (p11 ho hb hχ hq z₀) J) y=(χ y:ℂ)*z₀.val.ofLp.1 J y:=h2 hΩ
   rw [h2',zNT hy,Complex.ofReal_zero,zero_mul]
 · rw [indicator_of_notMem hΩ]
theorem p46 (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
   {q:ℕ} (hq:1 ≤ q) {χ:E n → ℝ} (hχ:ContDiff ℝ ∞ χ) (z₀:formDomain Ω q) (L:Idx n) :
   ∀ᵐ y:E n,y ∉ tsupport χ →
     output Ω (p11 ho hb hχ hq z₀).val.ofLp.2.ofLp.1 L y=0:=by
 let z:=p11 ho hb hχ hq z₀
 have hχc:ContDiff ℝ ∞ (Complex.ofRealCLM ∘ χ):=Complex.ofRealCLM.contDiff.comp hχ
 have hae:z.val.ofLp.2.ofLp.1 L =ᵐ[volume.restrict Ω] fun y =>
     (χ y:ℂ)*z₀.val.ofLp.2.ofLp.1 L y +
       ∑ i:Fin n,if i ∈ L then orderSign L i*(dbarCoeff i (Complex.ofRealCLM ∘ χ) y *
         z₀.val.ofLp.1 (L.erase i) y) else 0:=by
   change (mulC ho hb hχc.continuous z₀.val.ofLp.2.ofLp.1 L +
     (∑ i:Fin n,raise i (mulC ho hb (smooth_B hχc i).continuous z₀.val.ofLp.1)) L:ScalarL2 Ω)
     =ᵐ[volume.restrict Ω] _
   rw [WithLp.ofLp_sum,Finset.sum_apply]
   have hsum:=p1 Finset.univ
     (fun i:Fin n=>raise i (mulC ho hb (smooth_B hχc i).continuous z₀.val.ofLp.1) L)
   have hterm:∀ i ∈ (Finset.univ:Finset (Fin n)),
       (fun y=>(raise i (mulC ho hb (smooth_B hχc i).continuous z₀.val.ofLp.1) L) y)
       =ᵐ[volume.restrict Ω] fun y=>if i ∈ L then orderSign L i *
         (dbarCoeff i (Complex.ofRealCLM ∘ χ) y*z₀.val.ofLp.1 (L.erase i) y) else 0:=by
     intro i _
     rw [raise_apply]
     split
     · refine (Lp.coeFn_smul _ _).trans ?_
       filter_upwards [p4 ho hb (smooth_B hχc i).continuous z₀.val.ofLp.1 (L.erase i)] with y hy
       change orderSign L i*(mulC ho hb (smooth_B hχc i).continuous z₀.val.ofLp.1 (L.erase i)) y = _
       rw [hy]
     · exact (Lp.coeFn_zero _ _ _).trans (evA fun _=>by simp)
   have hall:=(ae_ball_iff Finset.univ.countable_toSet).mpr hterm
   filter_upwards [Lp.coeFn_add (mulC ho hb hχc.continuous z₀.val.ofLp.2.ofLp.1 L)
       (∑ i:Fin n,raise i (mulC ho hb (smooth_B hχc i).continuous z₀.val.ofLp.1) L),
     p4 ho hb hχc.continuous z₀.val.ofLp.2.ofLp.1 L,hsum,hall] with y h1 h2 h3 h4
   change (mulC ho hb hχc.continuous z₀.val.ofLp.2.ofLp.1 L +
     ∑ i:Fin n,raise i (mulC ho hb (smooth_B hχc i).continuous z₀.val.ofLp.1) L) y = _
   rw [h1,Pi.add_apply,h2,h3]
   simp only [Function.comp_apply,Complex.ofRealCLM_apply]
   congr 1; exact fSC fun i hi=>h4 i hi
 have hm:=(ae_restrict_iff' ho.measurableSet).mp hae
 filter_upwards [p29 ho.measurableSet z.val.ofLp.2.ofLp.1 L,hm] with y h1 h2 hy
 rw [h1]
 by_cases hΩ:y ∈ Ω
 · rw [indicator_of_mem hΩ,h2 hΩ,zNT hy,Complex.ofReal_zero,
     zero_mul,zero_add]
   apply sum_eq_zero; intro i _; split
   · have hsub':tsupport (Complex.ofRealCLM ∘ χ) ⊆ tsupport χ:=tsupport_comp_subset rfl χ
     simp [dbarCoeff,fdNT (fun h=>hy (hsub' h))]
   · rfl
 · rw [indicator_of_notMem hΩ]
theorem p47 {r:E n → ℝ} (hr:Definer Ω r) (hb:Bornology.IsBounded Ω)
   {q:ℕ} (hq:1 ≤ q) {χ:E n → ℝ} (hχ:ContDiff ℝ ∞ χ) (hcs:HasCompactSupport χ)
   (hsub:tsupport χ ⊆ Ω) (z₀:formDomain Ω q) :
   p0 Ω q (p11 hr.openSet hb hχ hq z₀) :=
 p44 hr hb hq hcs hsub (p11 hr.openSet hb hχ hq z₀)
   (p45 hr.openSet hb hq hχ z₀)
   (p46 hr.openSet hb hq hχ z₀)
end InteriorMain

section Reflect
def p48 (i:Fin n) (a:Idx n → ℂ):Idx n → ℂ :=
 fun L=>if i ∈ L then orderSign L i*a (L.erase i) else 0
def p49 (i:Fin n) (a:Idx n → ℂ):Idx n → ℂ :=
 fun K=>if i ∈ K then 0 else orderSign K i*a (insert i K)
theorem p50 (i j:Fin n) (a:Idx n → ℂ) (K:Idx n) :
   p49 i (p48 j a) K+p48 j (p49 i a) K=if i=j then a K else 0:=by
 by_cases e:i=j
 · subst j
   by_cases h:i ∈ K
   · have he:=sign_insert (K.erase i) i i (Finset.notMem_erase i K)
     simp only [Finset.insert_erase h,lt_self_iff_false,if_false,one_mul] at he
     simp [p48,p49,h,Finset.insert_erase h,← he,← mul_assoc,sign_square]
   · simp [p48,p49,h,sign_insert K i i h,← mul_assoc,sign_square]
 rw [if_neg e]
 by_cases hi:i ∈ K
 · simp [p48,p49,hi,e]
 by_cases hj:j ∈ K
 · have h₁:=sign_insert (K.erase j) i j (Finset.notMem_erase j K)
   rw [Finset.insert_erase hj] at h₁
   have h₂:=sign_insert K j i hi
   simp only [p48,p49,hi,hj,Finset.mem_insert,Finset.mem_erase,if_true,if_false,
     or_true,and_false,Finset.erase_insert_of_ne e,h₁,h₂]
   rcases lt_or_gt_of_ne e with h|h
   · simp [h,not_lt.mpr h.le]; ring
   · simp [h,not_lt.mpr h.le]; ring
 · simp [p48,p49,hi,hj,Ne.symm e]
theorem p51 (i j:Fin n) (a:Idx n → ℂ) (L:Idx n) :
   p48 i (p48 j a) L+p48 j (p48 i a) L=0:=by
 by_cases e:i=j
 · subst j; simp [p48]
 by_cases hi:i ∈ L
 · by_cases hj:j ∈ L
   · have h₁:=sign_insert (L.erase i) j i (Finset.notMem_erase i L)
     rw [Finset.insert_erase hi] at h₁
     have h₂:=sign_insert (L.erase j) i j (Finset.notMem_erase j L)
     rw [Finset.insert_erase hj] at h₂
     have he:(L.erase i).erase j=(L.erase j).erase i:=Finset.erase_right_comm
     simp only [p48,hi,hj,Finset.mem_erase,if_true,he]
     have s1:orderSign (L.erase i) j=(if i < j then -1 else 1)*orderSign L j:=by
       rw [h₁,← mul_assoc]; split <;> simp
     have s2:orderSign (L.erase j) i=(if j < i then -1 else 1)*orderSign L i:=by
       rw [h₂,← mul_assoc]; split <;> simp
     rw [s1,s2]
     rcases lt_or_gt_of_ne e with h|h
     · simp [h,not_lt.mpr h.le,e,Ne.symm e]; ring
     · simp [h,not_lt.mpr h.le,e,Ne.symm e]; ring
   · simp [p48,hi,hj]
 · simp [p48,hi]
def p52 (v:E n) (a:Idx n → ℂ):Idx n → ℂ :=
 fun L=>∑ i,v i*p48 i a L
def p53 (v:E n) (a:Idx n → ℂ):Idx n → ℂ :=
 fun K=>∑ i,conj (v i)*p49 i a K
theorem p54 (v w:E n) (a:Idx n → ℂ) (L:Idx n) :
   p52 v (p52 w a) L+p52 w (p52 v a) L=0:=by
 have h1 (i:Fin n) (b:Fin n → Idx n → ℂ) :
     p48 i (fun K=>∑ j,b j K) L=∑ j,p48 i (b j) L:=by
   unfold p48; split <;> simp [mul_sum]
 have h2 (i:Fin n) (c:ℂ) (b:Idx n → ℂ) :
     p48 i (fun K=>c*b K) L=c*p48 i b L:=by
   unfold p48; split <;> simp [mul_left_comm]
 have ew:p52 w a=fun K=>∑ j,w j*p48 j a K:=rfl
 have ev:p52 v a=fun K=>∑ j,v j*p48 j a K:=rfl
 change (∑ i,v i*p48 i (p52 w a) L)+(∑ i,w i*p48 i (p52 v a) L)=0
 rw [ew,ev]
 simp_rw [h1,h2,mul_sum]
 rw [sum_comm (f:=fun i j=>w i*(v j*p48 i (p48 j a) L)),
   ← sum_add_distrib]
 apply sum_eq_zero
 intro i _
 rw [← sum_add_distrib]
 apply sum_eq_zero
 intro j _
 have h:=p51 i j a L
 calc v i*(w j*p48 i (p48 j a) L)+w j*(v i*p48 j (p48 i a) L)
     = v i*w j*(p48 i (p48 j a) L+p48 j (p48 i a) L):=by ring
   _ = 0:=by rw [h,mul_zero]
theorem p55 (v:E n) (a:Idx n → ℂ):p52 v (p52 v a)=0:=by
 funext L
 change p52 v (p52 v a) L=0
 have h:=p54 v v a L
 exact mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num) (by linear_combination h)
theorem p56 (v w:E n) (a:Idx n → ℂ) (K:Idx n) :
   p53 v (p52 w a) K+p52 w (p53 v a) K=⟪v,w⟫_ℂ * a K:=by
 have h1 (i:Fin n) (b:Fin n → Idx n → ℂ) :
     p49 i (fun L=>∑ j,b j L) K=∑ j,p49 i (b j) K:=by
   unfold p49; split <;> simp [mul_sum]
 have h2 (i:Fin n) (c:ℂ) (b:Idx n → ℂ) :
     p49 i (fun L=>c*b L) K=c*p49 i b K:=by
   unfold p49; split <;> simp [mul_left_comm]
 have h3 (i:Fin n) (b:Fin n → Idx n → ℂ) :
     p48 i (fun L=>∑ j,b j L) K=∑ j,p48 i (b j) K:=by
   unfold p48; split <;> simp [mul_sum]
 have h4 (i:Fin n) (c:ℂ) (b:Idx n → ℂ) :
     p48 i (fun L=>c*b L) K=c*p48 i b K:=by
   unfold p48; split <;> simp [mul_left_comm]
 have ew:p52 w a=fun L=>∑ j,w j*p48 j a L:=rfl
 have iv:p53 v a=fun L=>∑ j,conj (v j)*p49 j a L:=rfl
 change (∑ i,conj (v i)*p49 i (p52 w a) K) +
   (∑ j,w j*p48 j (p53 v a) K)=⟪v,w⟫_ℂ * a K
 rw [ew,iv]
 simp_rw [h1,h2,h3,h4,mul_sum]
 rw [sum_comm (f:=fun j i=>w j*(conj (v i)*p48 j (p49 i a) K)),
   ← sum_add_distrib]
 have he (i:Fin n) :
     (∑ j,conj (v i)*(w j*p49 i (p48 j a) K)) +
       (∑ j,w j*(conj (v i)*p48 j (p49 i a) K)) =
     conj (v i)*w i*a K:=by
   rw [← sum_add_distrib]
   have ht (j:Fin n) :
       conj (v i)*(w j*p49 i (p48 j a) K) +
         w j*(conj (v i)*p48 j (p49 i a) K) =
       if i=j then conj (v i)*w i*a K else 0:=by
     have hc:=p50 i j a K
     calc conj (v i)*(w j*p49 i (p48 j a) K) +
           w j*(conj (v i)*p48 j (p49 i a) K)
         = conj (v i)*w j*(p49 i (p48 j a) K+p48 j (p49 i a) K):=by ring
       _ = conj (v i)*w j*(if i=j then a K else 0):=by rw [hc]
       _ = if i=j then conj (v i)*w i*a K else 0:=by split <;> simp_all
   simp_rw [ht,Finset.sum_ite_eq,Finset.mem_univ,if_true]
 simp_rw [he,← sum_mul,PiLp.inner_apply,RCLike.inner_apply]
 congr 1
 exact fSC fun i _=>mul_comm _ _
theorem p57 (v:E n) (a b:Idx n → ℂ) :
   ∑ L,conj (p52 v a L)*b L=∑ K,conj (a K)*p53 v b K:=by
 simp only [p52,p53,map_sum,map_mul,sum_mul,mul_sum]
 rw [sum_comm,sum_comm (f:=fun K i=>conj (a K)*(conj (v i)*p49 i b K))]
 refine fSC fun i _=>?_
 have hl (L:Idx n):conj (v i)*conj (p48 i a L)*b L =
     if i ∈ L then conj (v i)*conj (p48 i a L)*b L else 0:=by
   by_cases h:i ∈ L <;> simp [h,p48]
 have hr (K:Idx n):conj (a K)*(conj (v i)*p49 i b K) =
     if i ∉ K then conj (a K)*(conj (v i)*p49 i b K) else 0:=by
   by_cases h:i ∈ K <;> simp [h,p49]
 rw [fSC (fun L _=>hl L),fSC (fun K _=>hr K),
   ← Finset.sum_filter,← Finset.sum_filter]
 refine Finset.sum_bij' (fun K _=>K.erase i) (fun K _=>insert i K) ?_ ?_ ?_ ?_ ?_
 · simp
 · simp
 · exact fun K h=>Finset.insert_erase (Finset.mem_filter.mp h).2
 · exact fun K h=>Finset.erase_insert (Finset.mem_filter.mp h).2
 · intro K h
   have hi:=(Finset.mem_filter.mp h).2
   have he:=sign_insert (K.erase i) i i (Finset.notMem_erase i K)
   simp only [Finset.insert_erase hi,lt_self_iff_false,if_false,one_mul] at he
   simp only [p48,p49,hi,Finset.mem_erase,ne_eq,not_true_eq_false,false_and,if_true,
     if_false,Finset.insert_erase hi,map_mul,sign_conj,he]
   ring
def p58 (v:E n) (a:Idx n → ℂ):Idx n → ℂ :=
 fun L=>a L - 2*p52 v (p53 v a) L
theorem p59 (v:E n) (a b:Idx n → ℂ) :
   ∑ L,conj (p58 v a L)*b L=∑ L,conj (a L)*p58 v b L:=by
 simp only [p58,map_sub,map_mul,map_ofNat,sub_mul,mul_sub,sum_sub_distrib,
   mul_assoc,← mul_sum]
 congr 1
 have h1:=p57 v (p53 v a) b
 have h2:=congrArg (starRingEnd ℂ) (p57 v (p53 v b) a)
 simp only [map_sum,map_mul,starRingEnd_self_apply] at h2
 have h3:(∑ L,conj (a L)*(2*p52 v (p53 v b) L)) =
     2 * ∑ L,conj (a L)*p52 v (p53 v b) L:=by
   rw [mul_sum]; refine fSC fun L _=>by ring
 rw [h3,h1]
 congr 1
 simpa only [mul_comm] using h2.symm
theorem p60 (v:E n) (a b:Idx n → ℂ) (L:Idx n) :
   p52 v (fun K=>a K+b K) L=p52 v a L+p52 v b L:=by
 simp only [p52,p48,← sum_add_distrib]
 refine fSC fun i _=>?_
 split <;> ring
theorem p61 (v:E n) (a b:Idx n → ℂ) (L:Idx n) :
   p52 v (fun K=>a K - b K) L=p52 v a L - p52 v b L:=by
 simp only [p52,p48,← sum_sub_distrib]
 refine fSC fun i _=>?_
 split <;> ring
theorem p62 (v:E n) (c:ℂ) (a:Idx n → ℂ) (L:Idx n) :
   p52 v (fun K=>c*a K) L=c*p52 v a L:=by
 simp only [p52,p48,mul_sum]
 refine fSC fun i _=>?_
 split <;> ring
theorem p63 (v:E n) (a b:Idx n → ℂ) (K:Idx n) :
   p53 v (fun L=>a L - b L) K=p53 v a K - p53 v b K:=by
 simp only [p53,p49,← sum_sub_distrib]
 refine fSC fun i _=>?_
 split <;> ring
theorem p64 (v:E n) (c:ℂ) (a:Idx n → ℂ) (K:Idx n) :
   p53 v (fun L=>c*a L) K=c*p53 v a K:=by
 simp only [p53,p49,mul_sum]
 refine fSC fun i _=>?_
 split <;> ring
theorem p65 {v:E n} (hv:‖v‖ = 1) (a:Idx n → ℂ) :
   p58 v (p58 v a)=a:=by
 have hvv:⟪v,v⟫_ℂ = 1:=by
   rw [inner_self_eq_norm_sq_to_K,hv]; simp
 funext L
 have h1:p53 v (p52 v (p53 v a)) =
     fun K=>⟪v,v⟫_ℂ * p53 v a K - p52 v (p53 v (p53 v a)) K:=by
   funext K
   exact eq_sub_of_add_eq (p56 v v (p53 v a) K)
 have h2:p52 v (p53 v (p52 v (p53 v a))) L=p52 v (p53 v a) L:=by
   rw [h1,p61,p62,hvv,one_mul,p55,Pi.zero_apply,sub_zero]
 have h3:p53 v (p58 v a)=fun K=>p53 v a K - 2*p53 v (p52 v (p53 v a)) K:=by
   funext K
   exact (p63 v a (fun J=>2*p52 v (p53 v a) J) K).trans
     (by rw [p64])
 have h4:p52 v (p53 v (p58 v a)) L=-p52 v (p53 v a) L:=by
   rw [h3,p61,p62,h2]; ring
 change (a L - 2*p52 v (p53 v a) L) - 2*p52 v (p53 v (p58 v a)) L=a L
 rw [h4]; ring
theorem p66 {v:E n} (_hv:‖v‖ = 1) (w:E n) (a:Idx n → ℂ) :
   p58 v (p52 w a)=p52 (w - (2*⟪v,w⟫_ℂ) • v) (p58 v a):=by
 funext L
 have h1:p53 v (p52 w a)=fun K=>⟪v,w⟫_ℂ * a K - p52 w (p53 v a) K:=by
   funext K
   exact eq_sub_of_add_eq (p56 v w a K)
 have h2:p52 v (p52 w (p53 v a)) L=-p52 w (p52 v (p53 v a)) L :=
   eq_neg_of_add_eq_zero_left (p54 v w (p53 v a) L)
 have h3:p52 (w - (2*⟪v,w⟫_ℂ) • v) (p58 v a) L =
     p52 w (p58 v a) L - 2*⟪v,w⟫_ℂ * p52 v (p58 v a) L:=by
   simp only [p52,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,sub_mul,
     sum_sub_distrib,mul_assoc,← mul_sum]
 have h4:p52 v (p58 v a) L=p52 v a L:=by
   have hr:p58 v a=fun K=>a K - 2*p52 v (p53 v a) K:=rfl
   rw [hr,p61,p62,p55,Pi.zero_apply,mul_zero,sub_zero]
 have h5:p52 w (p58 v a) L=p52 w a L - 2*p52 w (p52 v (p53 v a)) L:=by
   have hr:p58 v a=fun K=>a K - 2*p52 v (p53 v a) K:=rfl
   rw [hr,p61,p62]
 rw [h3,h4,h5]
 change p52 w a L - 2*p52 v (p53 v (p52 w a)) L = _
 rw [h1,p61,p62,h2]
 ring
theorem p67 {v:E n} (hv:‖v‖ = 1) (w:E n) (a:Idx n → ℂ) :
   p58 v (p53 w a)=p53 (w - (2*⟪v,w⟫_ℂ) • v) (p58 v a):=by
 have hvv:⟪v,v⟫_ℂ = 1:=by
   rw [inner_self_eq_norm_sq_to_K,hv]; simp
 have hw:w - (2*⟪v,w⟫_ℂ) • v - (2*⟪v,w - (2*⟪v,w⟫_ℂ) • v⟫_ℂ) • v=w:=by
   rw [inner_sub_right,inner_smul_right,hvv,mul_one]
   have hc:(2:ℂ)*(⟪v,w⟫_ℂ - 2*⟪v,w⟫_ℂ)=-(2*⟪v,w⟫_ℂ):=by ring
   rw [hc,neg_smul,sub_neg_eq_add,sub_add_cancel]
 have he (b:Idx n → ℂ) :
     ∑ L,conj (b L)*p58 v (p53 w a) L =
       ∑ L,conj (b L)*p53 (w - (2*⟪v,w⟫_ℂ) • v) (p58 v a) L:=by
   rw [← p59,← p57,← p57,
     ← p59,p66 hv,hw]
 funext L
 have h:=he (fun K=>if K=L then 1 else 0)
 simpa using h
theorem p68 (v:E n) {q:ℕ} {a:Idx n → ℂ}
   (ha:∀ J,J.card ≠ q → a J=0) (L:Idx n) (hL:L.card ≠ q) :
   p58 v a L=0:=by
 simp only [p58,ha L hL,zero_sub,neg_eq_zero,mul_eq_zero]
 right
 apply sum_eq_zero
 intro i _
 rw [p48]
 split
 · rename_i hi
   simp only [p53,mul_eq_zero]
   right; right
   apply sum_eq_zero
   intro j _
   rw [p49]
   split
   · simp
   · rename_i hj
     have hc:(insert j (L.erase i)).card ≠ q:=by
       rw [Finset.card_insert_of_notMem hj,Finset.card_erase_of_mem hi]
       have:=Finset.card_pos.mpr ⟨i,hi⟩
       omega
     simp [ha _ hc]
 · simp
end Reflect

section LocalFrame
def p69 (r:E n → ℝ) (x:E n):E n :=
 WithLp.toLp 2 fun j=>dbarCoeff j (Complex.ofRealCLM ∘ r) x
theorem p70 {r:E n → ℝ} (hr:ContDiff ℝ ∞ r):ContDiff ℝ ∞ (p69 r) :=
 (contDiff_piLp 2).mpr fun j=>smooth_B (Complex.ofRealCLM.contDiff.comp hr) j
theorem p71 {r:E n → ℝ} (hr:ContDiff ℝ ∞ r) (x:E n) (j:Fin n) :
   p69 r x j =
     ((fderiv ℝ r x (EuclideanSpace.single j 1):ℂ) +
       Complex.I*(fderiv ℝ r x (EuclideanSpace.single j Complex.I):ℂ)) / 2:=by
 simp only [p69,WithLp.ofLp_toLp,dbarCoeff,
   fderiv_comp x Complex.ofRealCLM.differentiableAt (hr.differentiable (by simp) x),
   Complex.ofRealCLM.fderiv,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply]
theorem p72 (r:E n → ℝ) (u:Form n) (K:Idx n) (y:E n) :
   conj (advect (slice u K) (Complex.ofRealCLM ∘ r) y) =
     p53 (p69 r y) (fun J=>u J y) K:=by
 simp only [advect,map_sum,map_mul,starRingEnd_self_apply,p53,p69,WithLp.ofLp_toLp]
 refine fSC fun j _=>?_
 unfold slice p49
 split
 · simp
 · simp [mul_comm]
theorem p73 {r:E n → ℝ} (hr:Definer Ω r) {x₀:E n} (hx₀:x₀ ∈ frontier Ω) :
   ∃ (k:Fin n) (e:E n) (U₀:Set (E n)) (v:E n → E n) (β:E n → ℂ),
     ‖e‖ = 1 ∧ 0 < fderiv ℝ r x₀ e ∧ IsOpen U₀ ∧ x₀ ∈ U₀ ∧
     ContDiffOn ℝ ∞ v U₀ ∧ ContDiffOn ℝ ∞ β U₀ ∧
     (∀ x ∈ U₀,‖v x‖ = 1 ∧ β x ≠ 0 ∧ 0 < fderiv ℝ r x e) ∧
     (∀ x ∈ U₀,∀ a,p52 (p69 r x) (p58 (v x) a) =
       fun L=>β x*p58 (v x) (p52 (EuclideanSpace.single k 1) a) L) ∧
     (∀ x ∈ U₀,∀ a,p53 (p69 r x) (p58 (v x) a) =
       fun K=>conj (β x)*p58 (v x) (p53 (EuclideanSpace.single k 1) a) K):=by
 have hne:∃ k:Fin n,p69 r x₀ k ≠ 0:=by
   by_contra! h
   apply (hr.regular x₀ hx₀).2
   apply ContinuousLinearMap.ext
   intro w
   rw [along w (fderiv ℝ r x₀)]
   apply sum_eq_zero
   intro j _
   have hj:=h j
   rw [p71 hr.smooth] at hj
   have hre:=congrArg Complex.re hj
   have him:=congrArg Complex.im hj
   simp at hre him
   simp [hre,him]
 obtain ⟨k,hk⟩:=hne
 have he_ex:∃ e:E n,‖e‖ = 1 ∧ 0 < fderiv ℝ r x₀ e:=by
   have hk':=hk
   rw [p71 hr.smooth] at hk'
   by_cases h1:fderiv ℝ r x₀ (EuclideanSpace.single k 1) ≠ 0
   · rcases lt_or_gt_of_ne h1 with hlt | hgt
     · refine ⟨-EuclideanSpace.single k 1,by simp,by simp [hlt]⟩
     · refine ⟨EuclideanSpace.single k 1,by simp,hgt⟩
   · push Not at h1
     have h2:fderiv ℝ r x₀ (EuclideanSpace.single k Complex.I) ≠ 0:=by
       intro h2; apply hk'; simp [h1,h2]
     rcases lt_or_gt_of_ne h2 with hlt | hgt
     · refine ⟨-EuclideanSpace.single k Complex.I,by simp,by simp [hlt]⟩
     · refine ⟨EuclideanSpace.single k Complex.I,by simp,hgt⟩
 obtain ⟨e,he_norm,he_pos⟩:=he_ex
 let g:=p69 r
 have hg:ContDiff ℝ ∞ g:=p70 hr.smooth
 let U₀:Set (E n):={x | g x k ≠ 0 ∧ 0 < fderiv ℝ r x e}
 have hU₀:IsOpen U₀ :=
   (isOpen_ne.preimage ((PiLp.continuous_apply 2 _ k).comp hg.continuous)).inter
     (isOpen_lt continuous_const ((hr.smooth.continuous_fderiv (by simp)).clm_apply continuous_const))
 have hxU:x₀ ∈ U₀:=⟨hk,he_pos⟩
 let α:E n → ℂ:=fun x => -g x k / (‖g x k‖ : ℂ)
 let β:E n → ℂ:=fun x=>α x*(‖g x‖ : ℂ)
 let vt:E n → E n:=fun x=>conj (α x) • ((‖g x‖⁻¹:ℝ) • g x)
 let u:E n → E n:=fun x=>EuclideanSpace.single k (1:ℂ) - vt x
 let v:E n → E n:=fun x=>(‖u x‖⁻¹:ℝ) • u x
 have hgnz (x:E n) (hx:x ∈ U₀):g x ≠ 0:=fun h=>hx.1 (by simp [h])
 have hnorm_pos (x:E n) (hx:x ∈ U₀):0 < ‖g x‖ := norm_pos_iff.mpr (hgnz x hx)
 have hknorm_pos (x:E n) (hx:x ∈ U₀):0 < ‖g x k‖ := norm_pos_iff.mpr hx.1
 have hα_norm (x:E n) (hx:x ∈ U₀):‖α x‖ = 1:=by
   simp only [α,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg (nNN _),
     div_self (hknorm_pos x hx).ne']
 have hvt_norm (x:E n) (hx:x ∈ U₀):‖vt x‖ = 1:=by
   simp only [vt,norm_smul,RCLike.norm_conj,hα_norm x hx,one_mul,Real.norm_eq_abs,
     abs_inv,abs_of_pos (hnorm_pos x hx),inv_mul_cancel₀ (hnorm_pos x hx).ne']
 have hvt_k (x:E n) (hx:x ∈ U₀):vt x k=(-(‖g x k‖ / ‖g x‖):ℝ):=by
   simp only [vt,α,PiLp.smul_apply,smul_eq_mul,map_div₀,map_neg,Complex.conj_ofReal,
     Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_div]
   have hmul:conj (g x k)*g x k=(‖g x k‖ : ℂ) ^ 2:=by
     rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
   have hkn:(‖g x k‖ : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (hknorm_pos x hx).ne'
   have hgn:(‖g x‖ : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (hnorm_pos x hx).ne'
   calc -(conj (g x k)) / (‖g x k‖ : ℂ)*(((‖g x‖⁻¹:ℝ):ℂ)*g x k)
       = -(conj (g x k)*g x k) / ((‖g x k‖ : ℂ)*(‖g x‖ : ℂ)):=by
         push_cast; field_simp
     _ = -((‖g x k‖ : ℂ) ^ 2) / ((‖g x k‖ : ℂ)*(‖g x‖ : ℂ)):=by rw [hmul]
     _ = -((‖g x k‖ : ℂ) / (‖g x‖ : ℂ)):=by field_simp
 have hu_norm_sq (x:E n) (hx:x ∈ U₀):‖u x‖ ^ 2=2*(1+‖g x k‖ / ‖g x‖):=by
   have hek:‖(EuclideanSpace.single k (1:ℂ):E n)‖ = 1:=by simp
   have hi:⟪EuclideanSpace.single k (1:ℂ),vt x⟫_ℝ = -(‖g x k‖ / ‖g x‖):=by
     rw [PiLp.inner_apply,Finset.sum_eq_single k]
     · simp [hvt_k x hx,Complex.inner]
     · intro j _ hj; simp [hj]
     · simp
   rw [norm_sub_sq_real,hek,hvt_norm x hx,hi]
   ring
 have hu_nz (x:E n) (hx:x ∈ U₀):u x ≠ 0:=by
   intro h0
   have h1:=hu_norm_sq x hx
   rw [h0,norm_zero,zero_pow (by decide:2 ≠ 0)] at h1
   have hpos:0 < 2*(1+‖g x k‖ / ‖g x‖):=by
     have:0 ≤ ‖g x k‖ / ‖g x‖ := div_nonneg (nNN _) (nNN _)
     linarith
   linarith
 have hv_norm (x:E n) (hx:x ∈ U₀):‖v x‖ = 1:=by
   simp only [v,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (norm_pos_iff.mpr (hu_nz x hx)),
     inv_mul_cancel₀ (norm_pos_iff.mpr (hu_nz x hx)).ne']
 have hβ_nz (x:E n) (hx:x ∈ U₀):β x ≠ 0:=by
   simp only [β,ne_eq,mul_eq_zero,Complex.ofReal_eq_zero,not_or]
   exact ⟨fun h=>by have:=hα_norm x hx; simp [h] at this,(hnorm_pos x hx).ne'⟩
 have hgk_cd:ContDiffOn ℝ ∞ (fun x=>g x k) U₀ :=
   ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin n=>ℂ) k).contDiff.comp hg).contDiffOn
 have hnorm_gk:ContDiffOn ℝ ∞ (fun x=>‖g x k‖) U₀ :=
   fun x hx=>(hgk_cd x hx).norm ℝ hx.1
 have hnorm_g:ContDiffOn ℝ ∞ (fun x=>‖g x‖) U₀ :=
   fun x hx=>(hg.contDiffOn x hx).norm ℝ (hgnz x hx)
 have hα_cd:ContDiffOn ℝ ∞ α U₀:=by
   have heq:EqOn α (fun x=>(-(‖g x k‖⁻¹:ℝ)) • g x k) U₀:=fun x _=>by
     simp only [α,div_eq_inv_mul,Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_inv]
     ring
   exact (((hnorm_gk.inv fun x hx=>(hknorm_pos x hx).ne').neg).smul hgk_cd).congr heq
 have hβ_cd:ContDiffOn ℝ ∞ β U₀ :=
   hα_cd.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hnorm_g)
 have hvt_cd:ContDiffOn ℝ ∞ vt U₀:=by
   have h1:ContDiffOn ℝ ∞ (fun x=>(‖g x‖⁻¹:ℝ) • g x) U₀ :=
     (hnorm_g.inv fun x hx=>(hnorm_pos x hx).ne').smul hg.contDiffOn
   exact (Complex.conjCLE.contDiff.comp_contDiffOn hα_cd).smul h1
 have hu_cd:ContDiffOn ℝ ∞ u U₀:=contDiffOn_const.sub hvt_cd
 have hnorm_u:ContDiffOn ℝ ∞ (fun x=>‖u x‖) U₀ :=
   fun x hx=>(hu_cd x hx).norm ℝ (hu_nz x hx)
 have hv_cd:ContDiffOn ℝ ∞ v U₀ :=
   (hnorm_u.inv fun x hx=>(norm_pos_iff.mpr (hu_nz x hx)).ne').smul hu_cd
 have hrefl_vec (x:E n) (hx:x ∈ U₀) :
     EuclideanSpace.single k (1:ℂ) - (2*⟪v x,EuclideanSpace.single k 1⟫_ℂ) • v x=vt x:=by
   have hi:⟪u x,EuclideanSpace.single k (1:ℂ)⟫_ℂ = ((1+‖g x k‖ / ‖g x‖ : ℝ):ℂ):=by
     rw [PiLp.inner_apply,Finset.sum_eq_single k]
     · simp [u,hvt_k x hx]
     · intro j _ hj; simp [hj]
     · simp
   have hv_eq:v x=((‖u x‖⁻¹:ℝ):ℂ) • u x:=(Complex.coe_smul (‖u x‖⁻¹:ℝ) (u x)).symm
   have hinner:2*⟪v x,EuclideanSpace.single k (1:ℂ)⟫_ℂ = (‖u x‖ : ℂ):=by
     rw [hv_eq,inner_smul_left,hi,Complex.conj_ofReal]
     have hsq:((‖u x‖ : ℂ) ^ 2)=(2:ℂ)*((1+‖g x k‖ / ‖g x‖ : ℝ):ℂ):=by
       exact_mod_cast hu_norm_sq x hx
     have hunz:(‖u x‖ : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (hu_nz x hx)).ne'
     rw [Complex.ofReal_inv]
     field_simp
     linear_combination -hsq
   rw [hinner,hv_eq,smul_smul]
   have hunz:(‖u x‖ : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (hu_nz x hx)).ne'
   have hone:(‖u x‖ : ℂ)*((‖u x‖⁻¹:ℝ):ℂ)=1:=by
     rw [Complex.ofReal_inv,mul_inv_cancel₀ hunz]
   rw [hone,one_smul]
   simp [u]
 have hg_eq (x:E n) (hx:x ∈ U₀):g x = β x • vt x:=by
   simp only [β,vt,smul_smul]
   have h1:α x*conj (α x)=1:=by
     rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hα_norm x hx]; simp
   have hc:α x*(‖g x‖ : ℂ)*conj (α x)=(‖g x‖ : ℂ):=by
     calc α x*(‖g x‖ : ℂ)*conj (α x)=(α x*conj (α x))*(‖g x‖ : ℂ):=by ring
       _ = (‖g x‖ : ℂ):=by rw [h1,one_mul]
   rw [hc,← Complex.coe_smul,smul_smul,← Complex.ofReal_mul,
     mul_inv_cancel₀ (hnorm_pos x hx).ne',Complex.ofReal_one,one_smul]
 refine ⟨k,e,U₀,v,β,he_norm,he_pos,hU₀,hxU,hv_cd,hβ_cd,
   fun x hx=>⟨hv_norm x hx,hβ_nz x hx,hx.2⟩,?_,?_⟩
 · intro x hx a
   have h1:=p66 (hv_norm x hx) (EuclideanSpace.single k 1) a
   rw [hrefl_vec x hx] at h1
   funext L
   change p52 (g x) (p58 (v x) a) L = _
   rw [hg_eq x hx]
   have hext:p52 (β x • vt x) (p58 (v x) a) L = β x*p52 (vt x) (p58 (v x) a) L:=by
     simp only [p52,PiLp.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
   rw [hext,← h1]
 · intro x hx a
   have h1:=p67 (hv_norm x hx) (EuclideanSpace.single k 1) a
   rw [hrefl_vec x hx] at h1
   funext K
   change p53 (g x) (p58 (v x) a) K = _
   rw [hg_eq x hx]
   have hint:p53 (β x • vt x) (p58 (v x) a) K =
       conj (β x)*p53 (vt x) (p58 (v x) a) K:=by
     simp only [p53,PiLp.smul_apply,smul_eq_mul,map_mul,mul_assoc,← mul_sum]
   rw [hint,← h1]
end LocalFrame

section FlattenChart
open Filter
open scoped Topology
abbrev Tan (e:E n):=(Submodule.span ℝ ({e}:Set (E n)))ᗮ
def p74 (e:E n):E n →L[ℝ] E n :=
 ContinuousLinearMap.id ℝ (E n) - (innerSL ℝ e).smulRight e
theorem p75 (e x:E n):p74 e x=x - ⟪e,x⟫_ℝ • e:=rfl
theorem p76 {e:E n} (he:‖e‖ = 1) (x:E n):⟪e,p74 e x⟫_ℝ = 0:=by
 rw [p75,inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,
   mul_one,sub_self]
theorem p77 {e:E n} (he:‖e‖ = 1) (x:E n):p74 e x ∈ Tan e:=by
 rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
 exact p76 he x
theorem p78 {e:E n} (t:Tan e):⟪e,t.val⟫_ℝ = 0 :=
 Submodule.mem_orthogonal_singleton_iff_inner_right.mp t.property
theorem p79 {e:E n} (t:Tan e):p74 e t.val=t.val:=by
 rw [p75,p78 t,zero_smul,sub_zero]
def p80 (r:E n → ℝ) (e:E n) (x:E n):E n :=
 p74 e x+r x • e
theorem p81 {r:E n → ℝ} (hr:ContDiff ℝ ∞ r) (e:E n) :
   ContDiff ℝ ∞ (p80 r e) :=
 (p74 e).contDiff.add (hr.smul contDiff_const)
theorem p82 {r:E n → ℝ} {e:E n} (he:‖e‖ = 1) (x:E n) :
   ⟪e,p80 r e x⟫_ℝ = r x:=by
 rw [p80,inner_add_right,p76 he,zero_add,inner_smul_right,
   real_inner_self_eq_norm_sq,he,one_pow,mul_one]
theorem p83 {r:E n → ℝ} (hr:ContDiff ℝ ∞ r) (e x:E n) :
   HasFDerivAt (p80 r e) (p74 e+(fderiv ℝ r x).smulRight e) x :=
 (p74 e).hasFDerivAt.add ((hr.differentiable (by simp) x).hasFDerivAt.smul_const e)
theorem p84 {r:E n → ℝ} (hr:ContDiff ℝ ∞ r) (e x v:E n) :
   fderiv ℝ (p80 r e) x v=p74 e v+(fderiv ℝ r x v) • e:=by
 rw [(p83 hr e x).fderiv]
 rfl
def p85 {r:E n → ℝ} (_hr:ContDiff ℝ ∞ r) {e:E n} (he:‖e‖ = 1) {x:E n}
   (hpos:0 < fderiv ℝ r x e):E n ≃L[ℝ] E n:=by
 let L:E n →L[ℝ] E n:=p74 e+(fderiv ℝ r x).smulRight e
 have hinj:Function.Injective L:=by
   rw [injective_iff_map_eq_zero]
   intro v hv
   have h1:⟪e,L v⟫_ℝ = 0:=by rw [hv,inner_zero_right]
   simp only [L,add_apply,ContinuousLinearMap.smulRight_apply,
     inner_add_right,p76 he,zero_add,inner_smul_right,
     real_inner_self_eq_norm_sq,he,one_pow,mul_one] at h1
   have h2:p74 e v=0:=by
     simpa [L,h1] using hv
   have hv':v=⟪e,v⟫_ℝ • e:=by
     have:=p75 e v
     rw [h2] at this
     exact sub_eq_zero.mp this.symm
   rw [hv',map_smul,smul_eq_mul] at h1
   have hcoeff:⟪e,v⟫_ℝ = 0:=(mul_eq_zero.mp h1).resolve_right hpos.ne'
   rw [hv',hcoeff,zero_smul]
 have hbij:Function.Bijective L :=
   ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩
 exact ContinuousLinearEquiv.ofBijective L
   (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
theorem p86 {r:E n → ℝ} (hr:Definer Ω r) {e:E n} (he:‖e‖ = 1)
   {U₀:Set (E n)} (hU₀:IsOpen U₀) {x₀:E n} (hx₀:x₀ ∈ U₀)
   (hpos:∀ x ∈ U₀,0 < fderiv ℝ r x e) :
   ∃ φ:OpenPartialHomeomorph (E n) (E n),
     x₀ ∈ φ.source ∧ φ.source ⊆ U₀ ∧
     (∀ x ∈ φ.source,φ x=p80 r e x) ∧
     ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
     (∀ x ∈ φ.source,x ∈ Ω ↔ ⟪e,φ x⟫_ℝ < 0) ∧
     (∀ y ∈ φ.target,φ.symm y ∈ Ω ↔ ⟪e,y⟫_ℝ < 0):=by
 let L₀:E n ≃L[ℝ] E n:=p85 hr.smooth he (hpos x₀ hx₀)
 have hfd₀:HasFDerivAt (p80 r e) (L₀:E n →L[ℝ] E n) x₀ :=
   p83 hr.smooth e x₀
 let φ₀:=((p81 hr.smooth e).contDiffAt (x:=x₀)).toOpenPartialHomeomorph
   (p80 r e) hfd₀ (by simp)
 let W:Set (E n):=φ₀.source ∩ U₀
 have hW_open:IsOpen W:=φ₀.open_source.inter hU₀
 have hxW:x₀ ∈ W:=⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _,hx₀⟩
 let φ:=φ₀.restrOpen W hW_open
 have hsrc:φ.source=W:=by
   simp [φ,W,inter_eq_right.mpr inter_subset_left]
 have hφ_eq:∀ x ∈ φ.source,φ x=p80 r e x:=fun _ _=>rfl
 have hcd_symm:ContDiffOn ℝ ∞ φ.symm φ.target:=by
   intro y hy
   have hxy:φ.symm y ∈ φ.source:=φ.map_target hy
   have hxU:φ.symm y ∈ U₀:=(hsrc ▸ hxy).2
   let Lx:E n ≃L[ℝ] E n:=p85 hr.smooth he (hpos (φ.symm y) hxU)
   have hfdx:HasFDerivAt φ (Lx:E n →L[ℝ] E n) (φ.symm y) :=
     (p83 hr.smooth e (φ.symm y)).congr_of_eventuallyEq
       (evA fun _=>rfl)
   exact (φ.contDiffAt_symm hy hfdx ((p81 hr.smooth e).contDiffAt)).contDiffWithinAt
 refine ⟨φ,hsrc ▸ hxW,(hsrc ▸ inter_subset_right),hφ_eq,
   (p81 hr.smooth e).contDiffOn,hcd_symm,?_,?_⟩
 · intro x hx
   rw [hφ_eq x hx,p82 he,hr.negative]
 · intro y hy
   have hx:φ.symm y ∈ φ.source:=φ.map_target hy
   rw [hr.negative,← p82 (r:=r) he (φ.symm y),← hφ_eq (φ.symm y) hx,φ.right_inv hy]
def p87 (e:E n) (j:Fin n) (f:E n → ℂ) (y:E n):ℂ :=
 (fderiv ℝ f y (p74 e (EuclideanSpace.single j 1)) +
   Complex.I*fderiv ℝ f y (p74 e (EuclideanSpace.single j Complex.I))) / 2
def p88 (e:E n) (f:E n → ℂ) (y:E n):ℂ :=
 fderiv ℝ f y e
theorem p89 {r:E n → ℝ} (hr:ContDiff ℝ ∞ r) (e:E n) (j:Fin n)
   {f:E n → ℂ} {x:E n} (hf:DifferentiableAt ℝ f (p80 r e x)) :
   dbarCoeff j (f ∘ p80 r e) x =
     p87 e j f (p80 r e x)+p69 r x j*p88 e f (p80 r e x):=by
 have hd (v:E n):fderiv ℝ (f ∘ p80 r e) x v =
     fderiv ℝ f (p80 r e x) (p74 e v) +
       (fderiv ℝ r x v:ℂ)*fderiv ℝ f (p80 r e x) e:=by
   rw [fderiv_comp x hf ((p81 hr e).differentiable (by simp) x),
     ContinuousLinearMap.comp_apply,p84 hr,map_add,map_smul,Complex.real_smul]
 rw [dbarCoeff,hd,hd,p87,p88,p71 hr]
 ring
end FlattenChart

section Friedrichs
open Filter
open scoped Topology Convolution
def p90 (e:E n):Tan e →L[ℝ] E n:=(Tan e).subtypeL
def p91 (e:E n) (ε:ℝ) (f:E n → ℂ) (y:E n):ℂ :=
 p22 (p90 e) (moll (Tan e) ε) f y
theorem p92 {G F:Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
   [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
   [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
   [MeasurableSpace F] [BorelSpace F]
   (ι:G →L[ℝ] F) {H:F → G → ℂ} (hHm:Measurable (Function.uncurry H))
   {K:G → ℝ} (hK0:∀ t,0 ≤ K t) (hKm:Measurable K)
   (hKi:Integrable K (volume:Measure G)) (hHK:∀ y t,‖H y t‖ ≤ K t)
   {f:F → ℂ} (hfm:Measurable f) (hf:MemLp f 2 (volume:Measure F)) :
   MemLp (fun y=>∫ t:G,H y t*f (y - ι t)) 2 (volume:Measure F) ∧
     eLpNorm (fun y=>∫ t:G,H y t*f (y - ι t)) 2 (volume:Measure F) ≤
       ofReal (∫ t:G,K t)*eLpNorm f 2 (volume:Measure F):=by
 have hsm:StronglyMeasurable (fun y=>∫ t:G,H y t*f (y - ι t)):=by
   have hj:StronglyMeasurable (fun p:F × G=>H p.1 p.2*f (p.1 - ι p.2)) :=
     (hHm.mul (hfm.comp (measurable_fst.sub (ι.continuous.measurable.comp measurable_snd)))).stronglyMeasurable
   exact hj.integral_prod_right
 have hIK:∫⁻ t:G,ofReal (K t)=ofReal (∫ t:G,K t) :=
   (ofReal_integral_eq_lintegral_ofReal hKi (evA hK0)).symm
 have hsq (y:F):‖∫ t:G,H y t*f (y - ι t)‖ₑ ^ 2 ≤
     ofReal (∫ t:G,K t) * ∫⁻ t:G,ofReal (K t)*‖f (y - ι t)‖ₑ ^ 2:=by
   have hle1:‖∫ t:G,H y t*f (y - ι t)‖ₑ ≤ ∫⁻ t:G,ofReal (K t)*‖f (y - ι t)‖ₑ:=by
     refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t=>?_)
     rw [enorm_mul]
     refine mul_le_mul_of_nonneg_right ?_ bot_le
     rw [← ofReal_norm]
     exact ENNReal.ofReal_le_ofReal (hHK y t)
   have ha:Measurable fun t:G=>ofReal (Real.sqrt (K t)) :=
     ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hKm)
   have hb:Measurable fun t:G=>ofReal (Real.sqrt (K t))*‖f (y - ι t)‖ₑ :=
     ha.mul (hfm.comp (measurable_const.sub ι.continuous.measurable)).enorm
   have hcs:=p23 (volume:Measure G) ha.aemeasurable hb.aemeasurable
   have hprod (t:G):ofReal (Real.sqrt (K t)) *
       (ofReal (Real.sqrt (K t))*‖f (y - ι t)‖ₑ)=ofReal (K t)*‖f (y - ι t)‖ₑ:=by
     rw [← mul_assoc,← ofReal_mul (Real.sqrt_nonneg _),Real.mul_self_sqrt (hK0 t)]
   have hasq (t:G):ofReal (Real.sqrt (K t)) ^ 2=ofReal (K t):=by
     rw [sq,← ofReal_mul (Real.sqrt_nonneg _),Real.mul_self_sqrt (hK0 t)]
   have hbsq (t:G):(ofReal (Real.sqrt (K t))*‖f (y - ι t)‖ₑ) ^ 2 =
       ofReal (K t)*‖f (y - ι t)‖ₑ ^ 2:=by rw [mul_pow,hasq]
   simp_rw [hprod,hasq,hbsq] at hcs
   rw [hIK] at hcs
   exact (pow_le_pow_left' hle1 2).trans hcs
 have hjoint:Measurable fun p:F × G=>ofReal (K p.2)*‖f (p.1 - ι p.2)‖ₑ ^ 2 :=
   (ENNReal.measurable_ofReal.comp (hKm.comp measurable_snd)).mul
     (((hfm.comp (measurable_fst.sub (ι.continuous.measurable.comp measurable_snd))).enorm).pow_const 2)
 have hbound:(∫⁻ y:F,‖∫ t:G,H y t*f (y - ι t)‖ₑ ^ 2) ≤
     ofReal ((∫ t:G,K t) ^ 2) * ∫⁻ y:F,‖f y‖ₑ ^ 2:=by
   calc ∫⁻ y:F,‖∫ t:G,H y t*f (y - ι t)‖ₑ ^ 2
       ≤ ∫⁻ y:F,ofReal (∫ t:G,K t) *
           ∫⁻ t:G,ofReal (K t)*‖f (y - ι t)‖ₑ ^ 2:=lintegral_mono hsq
     _ = ofReal (∫ t:G,K t) *
           ∫⁻ y:F,∫⁻ t:G,ofReal (K t)*‖f (y - ι t)‖ₑ ^ 2 :=
         lintegral_const_mul _ hjoint.lintegral_prod_right'
     _ = ofReal (∫ t:G,K t) *
           ∫⁻ t:G,∫⁻ y:F,ofReal (K t)*‖f (y - ι t)‖ₑ ^ 2:=by
         rw [lintegral_lintegral_swap hjoint.aemeasurable]
     _ = ofReal (∫ t:G,K t) *
           ∫⁻ t:G,ofReal (K t) * ∫⁻ y:F,‖f y‖ₑ ^ 2:=by
         congr 1; refine lintegral_congr fun t=>?_
         have hm:Measurable (fun y:F=>‖f (y - ι t)‖ₑ ^ 2) :=
           ((hfm.comp (measurable_id.sub measurable_const)).enorm).pow_const 2
         rw [lintegral_const_mul _ hm,lintegral_sub_right_eq_self (fun y=>‖f y‖ₑ ^ 2) (ι t)]
     _ = ofReal ((∫ t:G,K t) ^ 2) * ∫⁻ y:F,‖f y‖ₑ ^ 2:=by
         have hm:Measurable (fun t:G=>ofReal (K t)) :=
           ENNReal.measurable_ofReal.comp hKm
         rw [lintegral_mul_const _ hm,hIK,← mul_assoc,← ofReal_mul (integral_nonneg hK0),sq]
 have hle:eLpNorm (fun y=>∫ t:G,H y t*f (y - ι t)) 2 (volume:Measure F) ≤
     ofReal (∫ t:G,K t)*eLpNorm f 2 (volume:Measure F):=by
   rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
     eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat,one_div,ENNReal.rpow_two]
   calc (∫⁻ y,‖∫ t:G,H y t*f (y - ι t)‖ₑ ^ 2) ^ (2:ℝ)⁻¹
       ≤ (ofReal ((∫ t,K t) ^ 2) * ∫⁻ y,‖f y‖ₑ ^ 2) ^ (2:ℝ)⁻¹ :=
         ENNReal.rpow_le_rpow hbound (by norm_num)
     _ = ofReal ((∫ t,K t) ^ 2) ^ (2:ℝ)⁻¹ * (∫⁻ y,‖f y‖ₑ ^ 2) ^ (2:ℝ)⁻¹ :=
         ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
     _ = ofReal (∫ t,K t)*(∫⁻ y,‖f y‖ₑ ^ 2) ^ (2:ℝ)⁻¹:=by
         rw [sq,ofReal_mul (integral_nonneg hK0),← sq,← ENNReal.rpow_natCast,
           ← ENNReal.rpow_mul]; norm_num
 exact ⟨⟨hsm.aestronglyMeasurable,hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)⟩,hle⟩
theorem p93 (e:E n) {ε:ℝ} (hε:0 < ε) {f:E n → ℂ} (hfm:Measurable f)
   (hf:MemLp f 2 (volume:Measure (E n))) :
   MemLp (p91 e ε f) 2 (volume:Measure (E n)) ∧
     eLpNorm (p91 e ε f) 2 (volume:Measure (E n)) ≤
       eLpNorm f 2 (volume:Measure (E n)):=by
 have h:=p26 (p90 e) (p15 hε) (p14 ε).continuous.measurable
   (p19 hε) hfm hf
 rw [p20 hε,ENNReal.ofReal_one,one_mul] at h
 exact h
theorem p94 (e:E n) {ε:ℝ} (hε:0 < ε) {φ:E n → ℂ} (hφ:ContDiff ℝ ∞ φ) :
   ContDiff ℝ ∞ (p91 e ε φ):=by
 let g:E n → Tan e → ℂ:=fun y t=>(moll (Tan e) ε t:ℂ) * φ (y - t.val)
 have hg_cd:ContDiff ℝ ∞ (Function.uncurry g) :=
   ((Complex.ofRealCLM.contDiff.comp (p14 ε)).comp contDiff_snd).mul
     (hφ.comp (contDiff_fst.sub ((p90 e).contDiff.comp contDiff_snd)))
 have hconv:p91 e ε φ = fun y =>
     (g y ⋆[p31,(volume:Measure (Tan e))] (fun _:Tan e=>(1:ℝ))) 0:=by
   funext y
   simp only [p91,p22,convolution_def,p31,ContinuousLinearMap.flip_apply,
     ContinuousLinearMap.lsmul_apply,one_smul,g,p90,Submodule.subtypeL_apply]
 rw [hconv,← contDiffOn_univ]
 exact contDiffOn_convolution_left_with_param_comp p31 contDiffOn_const isOpen_univ
   (isCompact_closedBall (0:Tan e) ε)
   (fun y t _ ht=>by
     have h0:moll (Tan e) ε t=0 :=
       zNT fun hm=>ht (p17 hε hm)
     simp [g,h0])
   (locallyIntegrable_const (1:ℝ)) hg_cd.contDiffOn
theorem p95 (e:E n) {ε:ℝ} (hε:0 < ε) {φ:E n → ℂ} :
   tsupport (p91 e ε φ) ⊆ cthickening ε (tsupport φ):=by
 refine closure_minimal ?_ Metric.isClosed_cthickening
 intro y hy
 by_contra hnot
 apply hy
 change ∫ t:Tan e,(moll (Tan e) ε t:ℂ) * φ (y - t.val)=0
 apply integral_eq_zero_of_ae
 refine evA fun t=>?_
 by_cases ht:t ∈ closedBall (0:Tan e) ε
 · have hnot':y - t.val ∉ tsupport φ:=by
     intro hmem
     apply hnot
     rw [mem_cthickening_iff]
     have hle:Metric.infEDist y (tsupport φ) ≤ edist y (y - t.val) :=
       Metric.infEDist_le_edist_of_mem hmem
     refine hle.trans ?_
     rw [edist_dist,dist_eq_norm,sub_sub_cancel]
     exact ENNReal.ofReal_le_ofReal (by simpa [mem_closedBall,dist_zero_right] using ht)
   simp [zNT hnot']
 · have h0:moll (Tan e) ε t=0 :=
     zNT fun hm=>ht (p17 hε hm)
   simp [h0]
theorem p96 (e:E n) {ε:ℝ} (hε:0 < ε) {φ:E n → ℂ}
   (hcs:HasCompactSupport φ):HasCompactSupport (p91 e ε φ) :=
 hcs.isCompact.cthickening.of_isClosed_subset (icT _) (p95 e hε)
theorem p97 (e:E n) {ε:ℝ} (hε:0 < ε) {φ:E n → ℂ}
   (hφ:ContDiff ℝ ∞ φ) (hcs:HasCompactSupport φ) (y v:E n) :
   fderiv ℝ (p91 e ε φ) y v=p91 e ε (fun z=>fderiv ℝ φ z v) y:=by
 obtain ⟨M,hM⟩:=(hcs.fderiv ℝ).isCompact.exists_bound_of_continuousOn
   (hφ.continuous_fderiv (by simp)).continuousOn
 have hM_all (z:E n):‖fderiv ℝ φ z‖ ≤ max M 0:=by
   by_cases hz:z ∈ tsupport (fderiv ℝ φ)
   · exact (hM z hz).trans (le_max_left _ _)
   · rw [zNT hz,norm_zero]; exact le_max_right _ _
 have hF:HasFDerivAt (p91 e ε φ)
     (∫ t:Tan e,(moll (Tan e) ε t:ℝ) • fderiv ℝ φ (y - t.val)) y:=by
   refine hasFDerivAt_integral_of_dominated_of_fderiv_le
     (F:=fun y t=>(moll (Tan e) ε t:ℂ) * φ (y - t.val))
     (F':=fun y t=>(moll (Tan e) ε t:ℝ) • fderiv ℝ φ (y - t.val))
     (bound:=fun t=>moll (Tan e) ε t*max M 0)
     (Metric.ball_mem_nhds y one_pos)
     (evA fun z =>
       ((Complex.ofRealCLM.continuous.comp (p14 ε).continuous).mul
         (hφ.continuous.comp (continuous_const.sub (p90 e).continuous))).aestronglyMeasurable)
     (((Complex.ofRealCLM.continuous.comp (p14 ε).continuous).mul
       (hφ.continuous.comp (continuous_const.sub (p90 e).continuous))).integrable_of_hasCompactSupport
         ((p18 hε).comp_left (g:=Complex.ofRealCLM) rfl |>.mul_right))
     (((p14 ε).continuous.smul ((hφ.continuous_fderiv (by simp)).comp
       (continuous_const.sub (p90 e).continuous))).aestronglyMeasurable)
     (evA fun t z _=>by
       rw [norm_smul,Real.norm_of_nonneg (p15 hε t)]
       exact mul_le_mul_of_nonneg_left (hM_all _) (p15 hε t))
     ((p19 hε).mul_const (max M 0))
     (evA fun t z _=>by
       have h1:HasFDerivAt (fun w=>w - t.val) (ContinuousLinearMap.id ℝ (E n)) z:=by
         simpa using (hasFDerivAt_id z).fun_sub (hasFDerivAt_const t.val z)
       have h2:HasFDerivAt (fun w=>φ (w - t.val)) (fderiv ℝ φ (z - t.val)) z:=by
         have h:=(hφ.differentiable (by simp) (z - t.val)).hasFDerivAt.comp z h1
         simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using h
       have h3:=h2.fun_const_smul (moll (Tan e) ε t:ℝ)
       simpa only [Complex.real_smul] using h3)
 rw [hF.fderiv]
 have hint:Integrable (fun t:Tan e=>(moll (Tan e) ε t:ℝ) • fderiv ℝ φ (y - t.val)) volume :=
   ((p14 ε).continuous.smul ((hφ.continuous_fderiv (by simp)).comp
     (continuous_const.sub (p90 e).continuous))).integrable_of_hasCompactSupport
       ((p18 hε).smul_right)
 rw [ContinuousLinearMap.integral_apply hint v]
 refine iCA (evA fun t=>?_)
 simp [Complex.real_smul,p90]
theorem p98 (e:E n) {K:Tan e → ℝ} (hKm:Measurable K)
   (hKi:Integrable K (volume:Measure (Tan e)))
   {f g:E n → ℂ} (hfm:Measurable f) (hf:MemLp f 2 (volume:Measure (E n)))
   (hgm:Measurable g) (hg:MemLp g 2 (volume:Measure (E n))) (s:ℝ) :
   Integrable (fun p:Tan e × E n=>(K p.1:ℂ)*(f (p.2+s • p.1.val)*g p.2))
     (volume.prod volume):=by
 have hadd:Continuous (fun p:Tan e × E n=>p.2+s • p.1.val) :=
   continuous_snd.add (Continuous.const_smul ((p90 e).continuous.comp continuous_fst) s)
 have hm:Measurable (fun p:Tan e × E n=>(K p.1:ℂ)*(f (p.2+s • p.1.val)*g p.2)) :=
   (Complex.continuous_ofReal.measurable.comp (hKm.comp measurable_fst)).mul
     ((hfm.comp hadd.measurable).mul (hgm.comp measurable_snd))
 rw [integrable_prod_iff hm.aestronglyMeasurable]
 have hshift (t:Tan e):MemLp (fun y:E n=>f (y+s • t.val)) 2 volume :=
   hf.comp_measurePreserving (mpAR volume (s • t.val))
 refine ⟨evA fun t=>((hshift t).integrable_mul hg).const_mul (K t:ℂ),?_⟩
 let C:ℝ:=(eLpNorm f 2 volume*eLpNorm g 2 volume).toReal
 have hbound (t:Tan e):∫ y:E n,‖(K t:ℂ)*(f (y+s • t.val)*g y)‖ ≤ ‖K t‖ * C:=by
   have heq:(∫ y:E n,‖(K t:ℂ)*(f (y+s • t.val)*g y)‖) =
       ‖K t‖ * ∫ y:E n,‖f (y+s • t.val)‖ * ‖g y‖ := by
     rw [← integral_const_mul]
     refine iCA (evA fun y=>by dsimp only; rw [norm_mul,norm_mul,Complex.norm_real])
   rw [heq]
   refine mul_le_mul_of_nonneg_left ?_ (nNN _)
   have hcs:=p23 (volume:Measure (E n))
     (a:=fun y=>‖f (y+s • t.val)‖ₑ) (b:=fun y=>‖g y‖ₑ)
     (hfm.comp (measurable_id.add measurable_const)).enorm.aemeasurable hgm.enorm.aemeasurable
   rw [lintegral_add_right_eq_self (fun y=>‖f y‖ₑ ^ 2) (s • t.val)] at hcs
   have hle_e:(∫⁻ y:E n,‖f (y+s • t.val)‖ₑ * ‖g y‖ₑ) ≤ eLpNorm f 2 volume*eLpNorm g 2 volume:=by
     rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
       eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
     simp only [ENNReal.toReal_ofNat,one_div,ENNReal.rpow_two]
     have hr:=ENNReal.rpow_le_rpow hcs (by norm_num:(0:ℝ) ≤ (2:ℝ)⁻¹)
     rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul,show (2:ℕ)*(2:ℝ)⁻¹ = 1 by norm_num,
       ENNReal.rpow_one,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hr
     exact hr
   have hint2:Integrable (fun y:E n=>‖f (y+s • t.val)‖ * ‖g y‖) volume :=
     (hshift t).norm.integrable_mul hg.norm
   have hof:ofReal (∫ y:E n,‖f (y+s • t.val)‖ * ‖g y‖) ≤ eLpNorm f 2 volume*eLpNorm g 2 volume:=by
     rw [ofReal_integral_eq_lintegral_ofReal hint2 (evA fun _=>by positivity)]
     exact (lintegral_congr fun y=>by rw [ofReal_mul (nNN _),ofReal_norm,ofReal_norm]).trans_le hle_e
   rw [← ENNReal.toReal_ofReal (integral_nonneg fun _=>by positivity)]
   exact toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hof
 refine (hKi.norm.mul_const C).mono' hm.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
   (evA fun t=>by
     rw [Real.norm_of_nonneg (integral_nonneg fun _=>nNN _)]
     exact hbound t)
theorem p99 (e:E n) {ε:ℝ} (hε:0 < ε) {f φ:E n → ℂ}
   (hfm:Measurable f) (hf:MemLp f 2 (volume:Measure (E n)))
   (hφc:Continuous φ) (hφcs:HasCompactSupport φ) :
   (∫ y:E n,f y*p91 e ε φ y)=∫ y:E n,p91 e ε f y * φ y:=by
 have hKm:Measurable (moll (Tan e) ε):=(p14 ε).continuous.measurable
 have hφlp:MemLp φ 2 volume:=hφc.memLp_of_hasCompactSupport hφcs
 have hj1:Integrable (Function.uncurry fun (y:E n) (t:Tan e) =>
     (moll (Tan e) ε t:ℂ)*(φ (y+(-1:ℝ) • t.val)*f y)) (volume.prod volume) :=
   (p98 e hKm (p19 hε) hφc.measurable hφlp hfm hf (-1)).swap
 have hj2:Integrable (Function.uncurry fun (t:Tan e) (y:E n) =>
     (moll (Tan e) ε t:ℂ)*(f (y+(-1:ℝ) • t.val) * φ y)) (volume.prod volume) :=
   p98 e hKm (p19 hε) hfm hf hφc.measurable hφlp (-1)
 have h1:(∫ y:E n,f y*p91 e ε φ y) =
     ∫ y:E n,∫ t:Tan e,(moll (Tan e) ε t:ℂ)*(φ (y+(-1:ℝ) • t.val)*f y):=by
   refine iCA (evA fun y=>?_)
   change f y * ∫ t:Tan e,(moll (Tan e) ε t:ℂ) * φ (y - t.val) = _
   rw [← integral_const_mul]
   refine iCA (evA fun t=>by simp [sub_eq_add_neg]; ring)
 have h2:(∫ y:E n,p91 e ε f y * φ y) =
     ∫ y:E n,∫ t:Tan e,(moll (Tan e) ε t:ℂ)*(f (y+(-1:ℝ) • t.val) * φ y):=by
   refine iCA (evA fun y=>?_)
   change (∫ t:Tan e,(moll (Tan e) ε t:ℂ)*f (y - t.val)) * φ y = _
   rw [← integral_mul_const]
   refine iCA (evA fun t=>by simp [sub_eq_add_neg]; ring)
 rw [h1,h2,integral_integral_swap hj1,← integral_integral_swap hj2]
 have h3:(∫ t:Tan e,∫ y:E n,(moll (Tan e) ε t:ℂ)*(φ (y+(-1:ℝ) • t.val)*f y)) =
     ∫ t:Tan e,∫ y:E n,(moll (Tan e) ε t:ℂ)*(f (y+t.val) * φ y):=by
   refine iCA (evA fun t=>?_)
   have hs:=(integral_add_right_eq_self (μ:=(volume:Measure (E n)))
     (fun y:E n=>(moll (Tan e) ε t:ℂ)*(φ (y+(-1:ℝ) • t.val)*f y)) t.val).symm
   refine hs.trans (iCA (evA fun y=>by simp [mul_comm]))
 rw [h3]
 simpa [p16,sub_eq_add_neg] using (integral_neg_eq_self
   (fun t:Tan e=>∫ y:E n,(moll (Tan e) ε t:ℂ)*(f (y+t.val) * φ y))
   (volume:Measure (Tan e))).symm
def h_100 (e:E n) (ε:ℝ) (v:Tan e) (f:E n → ℂ) (y:E n):ℂ :=
 ∫ t:Tan e,(fderiv ℝ (moll (Tan e) ε) t v:ℂ)*f (y - t.val)
theorem h_101 (e:E n) {ε:ℝ} (hε:0 < ε) (v:Tan e) {f:E n → ℂ}
   (hfm:Measurable f) (hf:MemLp f 2 (volume:Measure (E n))) :
   MemLp (h_100 e ε v f) 2 (volume:Measure (E n)):=by
 let K:Tan e → ℝ:=fun t=>‖fderiv ℝ (moll (Tan e) ε) t v‖
 have hKcd:Continuous K :=
   (((p14 ε).continuous_fderiv (by simp)).clm_apply continuous_const).norm
 have hKi:Integrable K volume :=
   hKcd.integrable_of_hasCompactSupport ((p18 hε).fderiv_apply ℝ v).norm
 exact (p92 (p90 e)
   (H:=fun (_:E n) (t:Tan e)=>(fderiv ℝ (moll (Tan e) ε) t v:ℂ))
   (Complex.continuous_ofReal.measurable.comp
     ((((p14 ε).continuous_fderiv (by simp)).clm_apply continuous_const).measurable.comp measurable_snd))
   (fun _=>nNN _) hKcd.measurable hKi
   (fun _ t=>by rw [Complex.norm_real]) hfm hf).1
theorem h_102 (e:E n) {ε:ℝ} (hε:0 < ε) (v:Tan e) {f φ:E n → ℂ}
   (hfm:Measurable f) (hf:MemLp f 2 (volume:Measure (E n)))
   (hφ:ContDiff ℝ ∞ φ) (hφcs:HasCompactSupport φ) :
   (∫ y:E n,p91 e ε f y*fderiv ℝ φ y v.val) =
     -(∫ y:E n,h_100 e ε v f y * φ y):=by
 have hKm:Measurable (moll (Tan e) ε):=(p14 ε).continuous.measurable
 have hdK_cd:ContDiff ℝ ∞ (fun t:Tan e=>fderiv ℝ (moll (Tan e) ε) t v) :=
   ((p14 ε).fderiv_right (by simp)).clm_apply contDiff_const
 have hdK_cs:HasCompactSupport (fun t:Tan e=>fderiv ℝ (moll (Tan e) ε) t v) :=
   (p18 hε).fderiv_apply ℝ v
 have hdK_int:Integrable (fun t:Tan e=>fderiv ℝ (moll (Tan e) ε) t v) volume :=
   hdK_cd.continuous.integrable_of_hasCompactSupport hdK_cs
 have hDφ_c:Continuous (fun y:E n=>fderiv ℝ φ y v.val) :=
   (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
 have hDφ_lp:MemLp (fun y:E n=>fderiv ℝ φ y v.val) 2 volume :=
   hDφ_c.memLp_of_hasCompactSupport (hφcs.fderiv_apply ℝ v.val)
 have hφ_lp:MemLp φ 2 volume:=hφ.continuous.memLp_of_hasCompactSupport hφcs
 have hj1:Integrable (Function.uncurry fun (y:E n) (t:Tan e) =>
     (moll (Tan e) ε t:ℂ)*(f (y+(-1:ℝ) • t.val)*fderiv ℝ φ y v.val)) (volume.prod volume) :=
   (p98 e hKm (p19 hε) hfm hf hDφ_c.measurable hDφ_lp (-1)).swap
 have hj2:Integrable (Function.uncurry fun (y:E n) (t:Tan e) =>
     (fderiv ℝ (moll (Tan e) ε) t v:ℂ)*(f (y+(-1:ℝ) • t.val) * φ y)) (volume.prod volume) :=
   (p98 e hdK_cd.continuous.measurable hdK_int hfm hf hφ.continuous.measurable hφ_lp (-1)).swap
 have h1:(∫ y:E n,p91 e ε f y*fderiv ℝ φ y v.val) =
     ∫ y:E n,∫ t:Tan e,(moll (Tan e) ε t:ℂ)*(f (y+(-1:ℝ) • t.val)*fderiv ℝ φ y v.val):=by
   refine iCA (evA fun y=>?_)
   change (∫ t:Tan e,(moll (Tan e) ε t:ℂ)*f (y - t.val))*fderiv ℝ φ y v.val = _
   rw [← integral_mul_const]
   refine iCA (evA fun t=>by simp [sub_eq_add_neg]; ring)
 have h2:(∫ y:E n,h_100 e ε v f y * φ y) =
     ∫ y:E n,∫ t:Tan e,(fderiv ℝ (moll (Tan e) ε) t v:ℂ)*(f (y+(-1:ℝ) • t.val) * φ y):=by
   refine iCA (evA fun y=>?_)
   change (∫ t:Tan e,(fderiv ℝ (moll (Tan e) ε) t v:ℂ)*f (y - t.val)) * φ y = _
   rw [← integral_mul_const]
   refine iCA (evA fun t=>by simp [sub_eq_add_neg]; ring)
 rw [h1,h2,integral_integral_swap hj1,integral_integral_swap hj2,← integral_neg]
 have hs1 (t:Tan e):(∫ y:E n,(moll (Tan e) ε t:ℂ)*(f (y+(-1:ℝ) • t.val)*fderiv ℝ φ y v.val)) =
     ∫ z:E n,(moll (Tan e) ε t:ℂ)*(f z*fderiv ℝ φ (z+t.val) v.val):=by
   simpa using (integral_add_right_eq_self (μ:=(volume:Measure (E n)))
     (fun y:E n=>(moll (Tan e) ε t:ℂ)*(f (y+(-1:ℝ) • t.val)*fderiv ℝ φ y v.val)) t.val).symm
 have hs2 (t:Tan e):(∫ y:E n,(fderiv ℝ (moll (Tan e) ε) t v:ℂ)*(f (y+(-1:ℝ) • t.val) * φ y)) =
     ∫ z:E n,(fderiv ℝ (moll (Tan e) ε) t v:ℂ)*(f z * φ (z+t.val)):=by
   simpa using (integral_add_right_eq_self (μ:=(volume:Measure (E n)))
     (fun y:E n=>(fderiv ℝ (moll (Tan e) ε) t v:ℂ)*(f (y+(-1:ℝ) • t.val) * φ y)) t.val).symm
 simp_rw [hs1,hs2]
 have hj1':Integrable (Function.uncurry fun (t:Tan e) (z:E n) =>
     (moll (Tan e) ε t:ℂ)*(f z*fderiv ℝ φ (z+t.val) v.val)) (volume.prod volume):=by
   have h:=p98 e hKm (p19 hε) hDφ_c.measurable hDφ_lp hfm hf 1
   simpa only [Function.uncurry_def,one_smul,mul_comm (f _)] using h
 have hj2':Integrable (Function.uncurry fun (t:Tan e) (z:E n) =>
     (fderiv ℝ (moll (Tan e) ε) t v:ℂ)*(f z * φ (z+t.val))) (volume.prod volume):=by
   have h:=p98 e hdK_cd.continuous.measurable hdK_int hφ.continuous.measurable hφ_lp hfm hf 1
   simpa only [Function.uncurry_def,one_smul,mul_comm (f _)] using h
 rw [integral_integral_swap hj1',integral_neg,integral_integral_swap hj2',← integral_neg]
 refine iCA (evA fun z=>?_)
 have hibp:(∫ t:Tan e,(moll (Tan e) ε t:ℂ)*fderiv ℝ (fun s:Tan e=>φ (z+s.val)) t v) =
     -(∫ t:Tan e,fderiv ℝ (fun s:Tan e=>(moll (Tan e) ε s:ℂ)) t v * φ (z+t.val)):=by
   have hc1:ContDiff ℝ ∞ (fun s:Tan e=>(moll (Tan e) ε s:ℂ)) :=
     Complex.ofRealCLM.contDiff.comp (p14 ε)
   have hc2:ContDiff ℝ ∞ (fun s:Tan e=>φ (z+s.val)) :=
     hφ.comp (contDiff_const.add (p90 e).contDiff)
   have hcs1:HasCompactSupport (fun s:Tan e=>(moll (Tan e) ε s:ℂ)) :=
     (p18 hε).comp_left (g:=Complex.ofRealCLM) rfl
   exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
     ((((hc1.continuous_fderiv (by simp)).clm_apply continuous_const).mul hc2.continuous).integrable_of_hasCompactSupport
       (HasCompactSupport.mul_right (hcs1.fderiv_apply ℝ v)))
     ((hc1.continuous.mul ((hc2.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
       (HasCompactSupport.mul_right hcs1))
     ((hc1.continuous.mul hc2.continuous).integrable_of_hasCompactSupport
       (HasCompactSupport.mul_right hcs1))
     (fun t _=>hc1.differentiable (by simp) t) (fun t _=>hc2.differentiable (by simp) t)
 have hd_φ (t:Tan e):fderiv ℝ (fun s:Tan e=>φ (z+s.val)) t v=fderiv ℝ φ (z+t.val) v.val:=by
   have h:=(hφ.differentiable (by simp) (z+t.val)).hasFDerivAt.comp t
     ((hasFDerivAt_const z t).fun_add (p90 e).hasFDerivAt)
   simpa [Function.comp_def,p90] using congrArg (fun L=>L v) h.fderiv
 have hd_m (t:Tan e):fderiv ℝ (fun s:Tan e=>(moll (Tan e) ε s:ℂ)) t v =
     (fderiv ℝ (moll (Tan e) ε) t v:ℂ):=by
   have h:=Complex.ofRealCLM.hasFDerivAt.comp t ((p14 ε).differentiable (by simp) t).hasFDerivAt
   simpa [Function.comp_def] using congrArg (fun L=>L v) h.fderiv
 simp_rw [hd_φ,hd_m] at hibp
 calc ∫ t:Tan e,(moll (Tan e) ε t:ℂ)*(f z*fderiv ℝ φ (z+t.val) v.val)
     = f z * ∫ t:Tan e,(moll (Tan e) ε t:ℂ)*fderiv ℝ φ (z+t.val) v.val:=by
       rw [← integral_const_mul]; refine iCA (evA fun t=>by ring)
   _ = -(f z * ∫ t:Tan e,(fderiv ℝ (moll (Tan e) ε) t v:ℂ) * φ (z+t.val)):=by
       rw [hibp,mul_neg]
   _ = -(∫ t:Tan e,(fderiv ℝ (moll (Tan e) ε) t v:ℂ)*(f z * φ (z+t.val))):=by
       rw [← integral_const_mul]; congr 1
       refine iCA (evA fun t=>by ring)
def h_103 (e:E n) (ε:ℝ) (A:E n → ℂ) (v:Tan e) (f:E n → ℂ) (y:E n):ℂ :=
 ∫ t:Tan e,((fderiv ℝ (moll (Tan e) ε) t v:ℂ)*(A (y - t.val) - A y) -
   (moll (Tan e) ε t:ℂ)*fderiv ℝ A y v.val)*f (y - t.val)
theorem h_104 {A:E n → ℂ} (hA:ContDiff ℝ ∞ A)
   (hAcs:HasCompactSupport A) :
   ∃ M:ℝ,0 ≤ M ∧ (∀ z:E n,‖fderiv ℝ A z‖ ≤ M) ∧
     ∀ y z:E n,‖A y - A z‖ ≤ M*‖y - z‖ := by
 obtain ⟨L,hL⟩:=(hAcs.fderiv ℝ).isCompact.exists_bound_of_continuousOn
   (hA.continuous_fderiv (by simp)).continuousOn
 let M:ℝ:=max L 0
 have hM0:0 ≤ M:=le_max_right _ _
 have hM_all (z:E n):‖fderiv ℝ A z‖ ≤ M:=by
   by_cases hz:z ∈ tsupport (fderiv ℝ A)
   · exact (hL z hz).trans (le_max_left _ _)
   · rw [zNT hz,norm_zero]; exact hM0
 refine ⟨M,hM0,hM_all,fun y z=>?_⟩
 exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ) (s:=univ)
   (fun w _=>hA.differentiable (by simp) w) (fun w _=>hM_all w) convex_univ
   (mem_univ z) (mem_univ y)
theorem h_105 {F:Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
   [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {ε:ℝ} (hε:0 < ε) :
   Integrable (fun x:F=>‖x‖ * ‖fderiv ℝ (moll F ε) x‖) (volume:Measure F):=by
 have hcont:Continuous (fun x:F=>‖x‖ * ‖fderiv ℝ (moll F ε) x‖) :=
   continuous_norm.mul ((p14 ε).continuous_fderiv (by simp)).norm
 have hcs:HasCompactSupport (fun x:F=>‖x‖ * ‖fderiv ℝ (moll F ε) x‖) :=
   HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:F) ε) fun x hx=>by
     by_contra hnot
     apply hx
     have h0:fderiv ℝ (moll F ε) x=0 :=
       fdNT fun hm=>hnot (p17 hε hm)
     simp [h0]
 exact hcont.integrable_of_hasCompactSupport hcs
theorem h_106 (e:E n) {A:E n → ℂ} (hA:ContDiff ℝ ∞ A)
   (hAcs:HasCompactSupport A) (v:Tan e) :
   ∃ C:ℝ,0 ≤ C ∧ ∀ {ε:ℝ},0 < ε → ∀ {f:E n → ℂ},Measurable f →
     MemLp f 2 (volume:Measure (E n)) →
     MemLp (h_103 e ε A v f) 2 (volume:Measure (E n)) ∧
       eLpNorm (h_103 e ε A v f) 2 (volume:Measure (E n)) ≤
         ofReal C*eLpNorm f 2 (volume:Measure (E n)):=by
 obtain ⟨M,hM0,hM_all,hlip_all⟩:=h_104 hA hAcs
 have hlip (y:E n) (t:Tan e):‖A (y - t.val) - A y‖ ≤ M*‖t‖ := by
   have h:=hlip_all (y - t.val) y
   simpa [sub_sub_cancel_left,norm_neg] using h
 let I0:ℝ:=∫ u:Tan e,‖u‖ * ‖fderiv ℝ ((p13 (Tan e)).normed (volume:Measure (Tan e))) u‖
 have hI0_nn:0 ≤ I0:=integral_nonneg fun u =>
   mul_nonneg (nNN u) (nNN (fderiv ℝ ((p13 (Tan e)).normed (volume:Measure (Tan e))) u))
 let C:ℝ:=M*‖v‖ * I0+M*‖v‖
 have hC0:0 ≤ C:=add_nonneg (mul_nonneg (mul_nonneg hM0 (nNN v)) hI0_nn)
   (mul_nonneg hM0 (nNN v))
 refine ⟨C,hC0,fun {ε} hε {f} hfm hf=>?_⟩
 let H:E n → Tan e → ℂ:=fun y t =>
   (fderiv ℝ (moll (Tan e) ε) t v:ℂ)*(A (y - t.val) - A y) -
     (moll (Tan e) ε t:ℂ)*fderiv ℝ A y v.val
 let K:Tan e → ℝ:=fun t=>M*‖v‖ * (‖t‖ * ‖fderiv ℝ (moll (Tan e) ε) t‖)+M*‖v‖ * moll (Tan e) ε t
 have hHm:Measurable (Function.uncurry H):=by
   have h1:Continuous (fun p:E n × Tan e=>(fderiv ℝ (moll (Tan e) ε) p.2 v:ℂ)) :=
     Complex.ofRealCLM.continuous.comp ((((p14 ε).continuous_fderiv (by simp)).clm_apply
       continuous_const).comp continuous_snd)
   have h2:Continuous (fun p:E n × Tan e=>A (p.1 - p.2.val) - A p.1) :=
     (hA.continuous.comp (continuous_fst.sub ((p90 e).continuous.comp continuous_snd))).sub
       (hA.continuous.comp continuous_fst)
   have h3:Continuous (fun p:E n × Tan e=>(moll (Tan e) ε p.2:ℂ)) :=
     Complex.ofRealCLM.continuous.comp ((p14 ε).continuous.comp continuous_snd)
   have h4:Continuous (fun p:E n × Tan e=>fderiv ℝ A p.1 v.val) :=
     ((hA.continuous_fderiv (by simp)).clm_apply continuous_const).comp continuous_fst
   exact ((h1.mul h2).sub (h3.mul h4)).measurable
 have hKcd:Continuous K :=
   (continuous_const.mul (continuous_norm.mul ((p14 ε).continuous_fderiv (by simp)).norm)).add
     (continuous_const.mul (p14 ε).continuous)
 have hi1:Integrable (fun t:Tan e=>‖t‖ * ‖fderiv ℝ (moll (Tan e) ε) t‖) volume :=
   h_105 hε
 have hKi:Integrable K volume:=(hi1.const_mul (M*‖v‖)).add ((p19 hε).const_mul (M*‖v‖))
 have hK0 (t:Tan e):0 ≤ K t :=
   add_nonneg (mul_nonneg (mul_nonneg hM0 (nNN v))
     (mul_nonneg (nNN t) (nNN (fderiv ℝ (moll (Tan e) ε) t))))
     (mul_nonneg (mul_nonneg hM0 (nNN v)) (p15 hε t))
 have hHK (y:E n) (t:Tan e):‖H y t‖ ≤ K t:=by
   refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
   · rw [norm_mul,Complex.norm_real]
     have h1:‖fderiv ℝ (moll (Tan e) ε) t v‖ ≤ ‖fderiv ℝ (moll (Tan e) ε) t‖ * ‖v‖ :=
       ContinuousLinearMap.le_opNorm _ _
     calc ‖fderiv ℝ (moll (Tan e) ε) t v‖ * ‖A (y - t.val) - A y‖
         ≤ (‖fderiv ℝ (moll (Tan e) ε) t‖ * ‖v‖)*(M*‖t‖) :=
           mul_le_mul h1 (hlip y t) (nNN _)
             (mul_nonneg (nNN (fderiv ℝ (moll (Tan e) ε) t)) (nNN v))
       _ = M*‖v‖ * (‖t‖ * ‖fderiv ℝ (moll (Tan e) ε) t‖):=by ring
   · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (p15 hε t)]
     have h1:‖fderiv ℝ A y v.val‖ ≤ M*‖v‖ :=
       (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hM_all y) (nNN _))
     calc moll (Tan e) ε t*‖fderiv ℝ A y v.val‖
         ≤ moll (Tan e) ε t*(M*‖v‖):=mul_le_mul_of_nonneg_left h1 (p15 hε t)
       _ = M*‖v‖ * moll (Tan e) ε t:=by ring
 have hint_K:∫ t:Tan e,K t=C:=by
   rw [integral_add (hi1.const_mul _) ((p19 hε).const_mul _),
     integral_const_mul,integral_const_mul,p21 hε,p20 hε,mul_one]
 have hres:=p92 (p90 e) hHm hK0 hKcd.measurable hKi hHK hfm hf
 rw [hint_K] at hres
 exact hres
theorem h_107 (e:E n) {ε:ℝ} (hε:0 < ε) {A:E n → ℂ} (hA:ContDiff ℝ ∞ A)
   (hAcs:HasCompactSupport A) (v:Tan e) {f φ:E n → ℂ}
   (hfm:Measurable f) (hf:MemLp f 2 (volume:Measure (E n)))
   (hφ:ContDiff ℝ ∞ φ) (hφcs:HasCompactSupport φ) :
   (∫ y:E n,A y*p91 e ε f y*fderiv ℝ φ y v.val) -
     (∫ y:E n,A y*f y*p91 e ε (fun z=>fderiv ℝ φ z v.val) y) =
     ∫ y:E n,h_103 e ε A v f y * φ y:=by
 have hKm:Measurable (moll (Tan e) ε):=(p14 ε).continuous.measurable
 have hdK_cd:ContDiff ℝ ∞ (fun t:Tan e=>fderiv ℝ (moll (Tan e) ε) t v) :=
   ((p14 ε).fderiv_right (by simp)).clm_apply contDiff_const
 have hdK_int:Integrable (fun t:Tan e=>fderiv ℝ (moll (Tan e) ε) t v) volume :=
   hdK_cd.continuous.integrable_of_hasCompactSupport ((p18 hε).fderiv_apply ℝ v)
 have hDφ_c:Continuous (fun y:E n=>fderiv ℝ φ y v.val) :=
   (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
 have hDφ_cs:HasCompactSupport (fun y:E n=>fderiv ℝ φ y v.val):=hφcs.fderiv_apply ℝ v.val
 have hAf_m:Measurable (fun y:E n=>A y*f y):=hA.continuous.measurable.mul hfm
 obtain ⟨MA,hMA⟩:=hAcs.isCompact.exists_bound_of_continuousOn hA.continuous.continuousOn
 have hMA_all (y:E n):‖A y‖ ≤ max MA 0:=by
   by_cases hy:y ∈ tsupport A
   · exact (hMA y hy).trans (le_max_left _ _)
   · rw [zNT hy,norm_zero]; exact le_max_right _ _
 have hAf_lp:MemLp (fun y:E n=>A y*f y) 2 volume :=
   hf.of_le_mul (c:=max MA 0) hAf_m.aestronglyMeasurable
     (evA fun y=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMA_all y) (nNN _))
 have hterm2:(∫ y:E n,A y*f y*p91 e ε (fun z=>fderiv ℝ φ z v.val) y) =
     ∫ y:E n,p91 e ε (fun z=>A z*f z) y*fderiv ℝ φ y v.val :=
   p99 e hε hAf_m hAf_lp hDφ_c hDφ_cs
 rw [hterm2]
 have hADφ_c:Continuous (fun y:E n=>A y*fderiv ℝ φ y v.val):=hA.continuous.mul hDφ_c
 have hADφ_lp:MemLp (fun y:E n=>A y*fderiv ℝ φ y v.val) 2 volume :=
   hADφ_c.memLp_of_hasCompactSupport (HasCompactSupport.mul_left hDφ_cs)
 have hDφ_lp:MemLp (fun y:E n=>fderiv ℝ φ y v.val) 2 volume :=
   hDφ_c.memLp_of_hasCompactSupport hDφ_cs
 have hAφ_c:Continuous (fun y:E n=>A y * φ y):=hA.continuous.mul hφ.continuous
 have hAφ_lp:MemLp (fun y:E n=>A y * φ y) 2 volume :=
   hAφ_c.memLp_of_hasCompactSupport (HasCompactSupport.mul_left hφcs)
 have hDAφ_c:Continuous (fun y:E n=>fderiv ℝ A y v.val * φ y) :=
   ((hA.continuous_fderiv (by simp)).clm_apply continuous_const).mul hφ.continuous
 have hDAφ_lp:MemLp (fun y:E n=>fderiv ℝ A y v.val * φ y) 2 volume :=
   hDAφ_c.memLp_of_hasCompactSupport (HasCompactSupport.mul_left hφcs)
 have hφ_lp:MemLp φ 2 volume:=hφ.continuous.memLp_of_hasCompactSupport hφcs
 have ht1:(∫ y:E n,A y*p91 e ε f y*fderiv ℝ φ y v.val) =
     ∫ y:E n,p91 e ε f y*(A y*fderiv ℝ φ y v.val) :=
   iCA (evA fun y=>by ring)
 have ht1_ibp:(∫ y:E n,p91 e ε f y*fderiv ℝ (fun z=>A z * φ z) y v.val) =
     -(∫ y:E n,h_100 e ε v f y*(A y * φ y)) :=
   h_102 e hε v hfm hf (hA.mul hφ) (HasCompactSupport.mul_left hφcs)
 have ht2_ibp:(∫ y:E n,p91 e ε (fun z=>A z*f z) y*fderiv ℝ φ y v.val) =
     -(∫ y:E n,h_100 e ε v (fun z=>A z*f z) y * φ y) :=
   h_102 e hε v hAf_m hAf_lp hφ hφcs
 have hprod_rule (y:E n):fderiv ℝ (fun z=>A z * φ z) y v.val =
     fderiv ℝ A y v.val * φ y+A y*fderiv ℝ φ y v.val:=by
   rw [fderiv_fun_mul (hA.differentiable (by simp) y) (hφ.differentiable (by simp) y)]
   simp only [add_apply,smul_apply,smul_eq_mul]; ring
 have htm_lp:=(p93 e hε hfm hf).1
 have hsplit:(∫ y:E n,p91 e ε f y*(A y*fderiv ℝ φ y v.val)) =
     -(∫ y:E n,h_100 e ε v f y*(A y * φ y)) -
       ∫ y:E n,p91 e ε f y*(fderiv ℝ A y v.val * φ y):=by
   have ha:=htm_lp.integrable_mul hDAφ_lp
   have hb:=htm_lp.integrable_mul hADφ_lp
   have heq:(∫ y:E n,p91 e ε f y*fderiv ℝ (fun z=>A z * φ z) y v.val) =
       (∫ y:E n,p91 e ε f y*(fderiv ℝ A y v.val * φ y)) +
         ∫ y:E n,p91 e ε f y*(A y*fderiv ℝ φ y v.val):=by
     simp_rw [hprod_rule,mul_add]
     exact integral_add ha hb
   rw [heq] at ht1_ibp
   linear_combination ht1_ibp
 rw [ht1,hsplit,ht2_ibp]
 have hi1:Integrable (fun y:E n=>h_100 e ε v (fun z=>A z*f z) y * φ y) volume :=
   (h_101 e hε v hAf_m hAf_lp).integrable_mul hφ_lp
 have hi2:Integrable (fun y:E n=>h_100 e ε v f y*(A y * φ y)) volume :=
   (h_101 e hε v hfm hf).integrable_mul hAφ_lp
 have hi3:Integrable (fun y:E n=>p91 e ε f y*(fderiv ℝ A y v.val * φ y)) volume :=
   htm_lp.integrable_mul hDAφ_lp
 have hi12:Integrable (fun y:E n =>
     h_100 e ε v (fun z=>A z*f z) y * φ y -
       h_100 e ε v f y*(A y * φ y)) volume:=hi1.sub hi2
 have hcomb : -(∫ y:E n,h_100 e ε v f y*(A y * φ y)) -
     (∫ y:E n,p91 e ε f y*(fderiv ℝ A y v.val * φ y)) -
     -(∫ y:E n,h_100 e ε v (fun z=>A z*f z) y * φ y) =
     ∫ y:E n,(h_100 e ε v (fun z=>A z*f z) y * φ y -
       h_100 e ε v f y*(A y * φ y) -
       p91 e ε f y*(fderiv ℝ A y v.val * φ y)):=by
   rw [integral_sub hi12 hi3,integral_sub hi1 hi2]; ring
 rw [hcomb]
 have hae1:=p27 (p90 e) (fun _=>nNN _)
   ((((p14 ε).continuous_fderiv (by simp)).clm_apply continuous_const).norm.measurable)
   ((((p14 ε).continuous_fderiv (by simp)).clm_apply continuous_const).norm.integrable_of_hasCompactSupport
     ((p18 hε).fderiv_apply ℝ v).norm) hfm hf
 have hae2:=p27 (p90 e) (p15 hε) hKm (p19 hε) hfm hf
 refine iCA ?_
 filter_upwards [hae1,hae2] with y hy1 hy2
 have hi_a:Integrable (fun t:Tan e=>(fderiv ℝ (moll (Tan e) ε) t v:ℂ)*(A (y - t.val)*f (y - t.val))) volume:=by
   refine (hy1.norm.const_mul (max MA 0)).mono' ?_ (evA fun t=>?_)
   · exact ((Complex.continuous_ofReal.measurable.comp hdK_cd.continuous.measurable).mul
       (hAf_m.comp (measurable_const.sub (p90 e).continuous.measurable))).aestronglyMeasurable
   · rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
       Real.norm_of_nonneg (nNN _),mul_left_comm]
     exact mul_le_mul_of_nonneg_right (hMA_all _) (mul_nonneg (nNN _) (nNN _))
 have hi_b:Integrable (fun t:Tan e=>(fderiv ℝ (moll (Tan e) ε) t v:ℂ)*(A y*f (y - t.val))) volume:=by
   refine (hy1.norm.const_mul ‖A y‖).mono' ?_ (evA fun t=>?_)
   · exact ((Complex.continuous_ofReal.measurable.comp hdK_cd.continuous.measurable).mul
       (measurable_const.mul (hfm.comp (measurable_const.sub (p90 e).continuous.measurable)))).aestronglyMeasurable
   · rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
       Real.norm_of_nonneg (nNN _),mul_left_comm]; exact le_rfl
 have hi_c:Integrable (fun t:Tan e=>(moll (Tan e) ε t:ℂ)*(fderiv ℝ A y v.val*f (y - t.val))) volume:=by
   refine (hy2.norm.const_mul ‖fderiv ℝ A y v.val‖).mono' ?_ (evA fun t=>?_)
   · exact ((Complex.continuous_ofReal.measurable.comp hKm).mul
       (measurable_const.mul (hfm.comp (measurable_const.sub (p90 e).continuous.measurable)))).aestronglyMeasurable
   · rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,
       Real.norm_of_nonneg (p15 hε t),mul_left_comm]
     exact le_rfl
 have hpoint:h_100 e ε v (fun z=>A z*f z) y -
     h_100 e ε v f y*A y - p91 e ε f y*fderiv ℝ A y v.val=h_103 e ε A v f y:=by
   unfold h_100 p91 p22 h_103
   have hmul_b:(∫ t:Tan e,(fderiv ℝ (moll (Tan e) ε) t v:ℂ)*f (y - t.val))*A y =
       ∫ t:Tan e,(fderiv ℝ (moll (Tan e) ε) t v:ℂ)*(A y*f (y - t.val)):=by
     rw [← integral_mul_const]; refine iCA (evA fun t=>by ring)
   have hmul_c:(∫ t:Tan e,(moll (Tan e) ε t:ℂ)*f (y - t.val))*fderiv ℝ A y v.val =
       ∫ t:Tan e,(moll (Tan e) ε t:ℂ)*(fderiv ℝ A y v.val*f (y - t.val)):=by
     rw [← integral_mul_const]; refine iCA (evA fun t=>by ring)
   change (∫ t:Tan e,(fderiv ℝ (moll (Tan e) ε) t v:ℂ)*(A (y - t.val)*f (y - t.val))) -
     (∫ t:Tan e,(fderiv ℝ (moll (Tan e) ε) t v:ℂ)*f (y - t.val))*A y -
     (∫ t:Tan e,(moll (Tan e) ε t:ℂ)*f (y - t.val))*fderiv ℝ A y v.val = _
   have hi_ab:Integrable (fun t:Tan e =>
       (fderiv ℝ (moll (Tan e) ε) t v:ℂ)*(A (y - t.val)*f (y - t.val)) -
         (fderiv ℝ (moll (Tan e) ε) t v:ℂ)*(A y*f (y - t.val))) volume:=hi_a.sub hi_b
   rw [hmul_b,hmul_c,← integral_sub hi_a hi_b,← integral_sub hi_ab hi_c]
   refine iCA (evA fun t=>by ring)
 calc h_100 e ε v (fun z=>A z*f z) y * φ y -
       h_100 e ε v f y*(A y * φ y) -
       p91 e ε f y*(fderiv ℝ A y v.val * φ y)
     = (h_100 e ε v (fun z=>A z*f z) y - h_100 e ε v f y*A y -
         p91 e ε f y*fderiv ℝ A y v.val) * φ y:=by ring
   _ = h_103 e ε A v f y * φ y:=by rw [hpoint]
end Friedrichs

section NormalMoll
open Filter
open scoped Topology
def h_108 (e:E n) (shift σ:ℝ) (f:E n → ℂ) (x:E n):ℂ :=
 p32 (moll (E n) σ) (fun z=>f (z+shift • e)) x
theorem h_109 (e:E n) (shift:ℝ) {σ:ℝ} (hσ:0 < σ)
   {f:E n → ℂ} (hf:MemLp f 2 (volume:Measure (E n))) :
   ContDiff ℝ ∞ (h_108 e shift σ f) :=
 p35 (p14 σ) (p18 hσ)
   (hf.comp_measurePreserving (mpAR volume (shift • e)))
theorem h_110 (e:E n) (shift:ℝ) {σ:ℝ} (hσ:0 < σ)
   {f:E n → ℂ} (hfm:Measurable f) (hf:MemLp f 2 (volume:Measure (E n))) :
   MemLp (h_108 e shift σ f) 2 (volume:Measure (E n)) ∧
     eLpNorm (h_108 e shift σ f) 2 (volume:Measure (E n)) ≤
       eLpNorm f 2 (volume:Measure (E n)):=by
 have hsh_lp:MemLp (fun z:E n=>f (z+shift • e)) 2 volume :=
   hf.comp_measurePreserving (mpAR volume (shift • e))
 have hsc:=p26 (ContinuousLinearMap.id ℝ (E n)) (p15 hσ)
   (p14 σ).continuous.measurable (p19 hσ)
   (hfm.comp (measurable_id.add measurable_const)) hsh_lp
 rw [p20 hσ,ENNReal.ofReal_one,one_mul] at hsc
 have heq:h_108 e shift σ f =
     p22 (ContinuousLinearMap.id ℝ (E n)) (moll (E n) σ) (fun z=>f (z+shift • e)):=by
   funext x; exact p34 _ _ x
 have heLp_eq:eLpNorm (fun z:E n=>f (z+shift • e)) 2 volume=eLpNorm f 2 volume :=
   eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (mpAR volume (shift • e))
 rw [heq,← heLp_eq]
 exact hsc
theorem h_111 (e:E n) (shift:ℝ) {σ:ℝ} (hσ:0 < σ)
   {Kset:Set (E n)} {f:E n → ℂ} (hsupp:∀ᵐ y:E n,y ∉ Kset → f y=0) :
   tsupport (h_108 e shift σ f) ⊆
     cthickening (σ + |shift| * ‖e‖) Kset:=by
 refine closure_minimal ?_ Metric.isClosed_cthickening
 intro x hx
 by_contra hnot
 apply hx
 change ∫ z:E n,(moll (E n) σ (x - z):ℂ)*f (z+shift • e)=0
 apply integral_eq_zero_of_ae
 have hsh:∀ᵐ z:E n,z+shift • e ∉ Kset → f (z+shift • e)=0 :=
   (mpAR (volume:Measure (E n)) (shift • e)).quasiMeasurePreserving.ae hsupp
 filter_upwards [hsh] with z hz
 by_cases hzK:z+shift • e ∈ Kset
 · have hdist:σ < dist x z:=by
     have h1:ofReal (σ + |shift| * ‖e‖) < Metric.infEDist x Kset:=by
       rwa [mem_cthickening_iff,not_le] at hnot
     have h2:Metric.infEDist x Kset ≤ edist x (z+shift • e) :=
       Metric.infEDist_le_edist_of_mem hzK
     have h3:σ + |shift| * ‖e‖ < dist x (z+shift • e):=by
       by_contra hle; push Not at hle
       exact (h1.trans_le (h2.trans_eq (edist_dist _ _))).not_ge (ENNReal.ofReal_le_ofReal hle)
     have htri:dist x (z+shift • e) ≤ dist x z + |shift| * ‖e‖ := by
       calc dist x (z+shift • e) ≤ dist x z+dist z (z+shift • e):=dist_triangle _ _ _
         _ = dist x z + |shift| * ‖e‖ := by
             congr 1; rw [dist_eq_norm,sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs]
     linarith
   have h0:moll (E n) σ (x - z)=0:=by
     apply zNT
     intro hmem
     have hb':=p17 hσ hmem
     rw [mem_closedBall,dist_zero_right,← dist_eq_norm] at hb'
     linarith
   simp [h0]
 · simp [hz hzK]
theorem h_112 {e:E n} (he:‖e‖ = 1) {δ σ:ℝ} (hσ:0 < σ)
   (hσ2:σ < δ / 2) {f:E n → ℂ} (hneg:∀ᵐ y:E n,0 ≤ ⟪e,y⟫_ℝ → f y=0)
   {x:E n} (hx : -δ / 2 < ⟪e,x⟫_ℝ):h_108 e δ σ f x=0:=by
 change ∫ z:E n,(moll (E n) σ (x - z):ℂ)*f (z + δ • e)=0
 apply integral_eq_zero_of_ae
 have hsh:∀ᵐ z:E n,0 ≤ ⟪e,z + δ • e⟫_ℝ → f (z + δ • e)=0 :=
   (mpAR (volume:Measure (E n)) (δ • e)).quasiMeasurePreserving.ae hneg
 filter_upwards [hsh] with z hz
 by_cases hball:x - z ∈ closedBall (0:E n) σ
 · rw [mem_closedBall,dist_zero_right] at hball
   have hcauchy : |⟪e,x - z⟫_ℝ| ≤ σ:=by
     calc |⟪e,x - z⟫_ℝ| ≤ ‖e‖ * ‖x - z‖ := abs_real_inner_le_norm _ _
       _ = ‖x - z‖ := by rw [he,one_mul]
       _ ≤ σ:=hball
   have hge:0 ≤ ⟪e,z + δ • e⟫_ℝ:=by
     rw [inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one]
     have hsub:⟪e,x⟫_ℝ - ⟪e,z⟫_ℝ ≤ σ:=by
       rw [← inner_sub_right]; exact (le_abs_self _).trans hcauchy
     linarith
   simp [hz hge]
 · have h0:moll (E n) σ (x - z)=0 :=
     zNT fun hm=>hball (p17 hσ hm)
   simp [h0]
theorem h_113 (e:E n) (shift:ℝ) {σ:ℝ} (hσ:0 < σ)
   {g:E n → ℂ} (hg:MemLp g 2 (volume:Measure (E n))) (x v:E n) :
   fderiv ℝ (h_108 e shift σ g) x v =
     -(∫ y:E n,g y*fderiv ℝ (fun w=>(moll (E n) σ (x+shift • e - w):ℂ)) y v):=by
 have hsh_lp:MemLp (fun z:E n=>g (z+shift • e)) 2 volume :=
   hg.comp_measurePreserving (mpAR volume (shift • e))
 change fderiv ℝ (p32 (moll (E n) σ) (fun z=>g (z+shift • e))) x v = _
 rw [p36 (p14 σ) (p18 hσ) hsh_lp x v]
 have hshift:=(integral_add_right_eq_self (μ:=(volume:Measure (E n)))
   (fun z:E n=>(fderiv ℝ (moll (E n) σ) (x - z) v:ℂ)*g (z+shift • e)) (-shift • e)).symm
 rw [hshift,← integral_neg]
 refine iCA (evA fun y=>?_)
 have heq:x - (y + -shift • e)=x+shift • e - y:=by
   rw [neg_smul]; abel
 have hy:y + -shift • e+shift • e=y:=by
   rw [neg_smul,add_assoc,neg_add_cancel,add_zero]
 dsimp only
 rw [heq,hy,p37 (p14 σ)]
 ring
theorem h_114 (e:E n) (shift:ℝ) {ε σ:ℝ} (hε:0 < ε) (hσ:0 < σ)
   (v:Tan e) {f:E n → ℂ} (hfm:Measurable f) (hf:MemLp f 2 (volume:Measure (E n))) (x:E n) :
   fderiv ℝ (h_108 e shift σ (p91 e ε f)) x v.val =
     h_108 e shift σ (h_100 e ε v f) x:=by
 have htm:=(p93 e hε hfm hf).1
 rw [h_113 e shift hσ htm x v.val]
 let φ:E n → ℂ:=fun w=>(moll (E n) σ (x+shift • e - w):ℂ)
 have hφ_cd:ContDiff ℝ ∞ φ :=
   Complex.ofRealCLM.contDiff.comp ((p14 σ).comp (contDiff_const.sub contDiff_id))
 have hφ_cs:HasCompactSupport φ:=by
   refine (isCompact_closedBall (x+shift • e) σ).of_isClosed_subset (icT _) ?_
   refine closure_minimal ?_ Metric.isClosed_closedBall
   intro w hw
   have h1:=p17 hσ
     (subset_closure fun (h0:moll (E n) σ (x+shift • e - w)=0)=>hw (by simp [φ,h0]))
   rw [mem_closedBall,dist_zero_right,← dist_eq_norm,dist_comm] at h1
   exact h1
 rw [h_102 e hε v hfm hf hφ_cd hφ_cs,neg_neg]
 unfold h_108 p32
 have hshift:=integral_add_right_eq_self (μ:=(volume:Measure (E n)))
   (fun z:E n=>(moll (E n) σ (x - z):ℂ)*h_100 e ε v f (z+shift • e)) (-shift • e)
 rw [← hshift]
 refine iCA (evA fun y=>?_)
 have heq:x - (y + -shift • e)=x+shift • e - y:=by rw [neg_smul]; abel
 have hy:y + -shift • e+shift • e=y:=by rw [neg_smul,add_assoc,neg_add_cancel,add_zero]
 dsimp only; rw [heq,hy,mul_comm]
theorem h_115 (e:E n) (shift:ℝ) {σ:ℝ} (hσ:0 < σ)
   {W:Set (E n)} {g h:E n → ℂ} (hg:MemLp g 2 (volume:Measure (E n)))
   (hweak:∀ φ:E n → ℂ,ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
     (∫ y:E n,g y*fderiv ℝ φ y e)=-(∫ y:E n,h y * φ y))
   {x:E n} (hx:closedBall (x+shift • e) σ ⊆ W) :
   fderiv ℝ (h_108 e shift σ g) x e=h_108 e shift σ h x:=by
 rw [h_113 e shift hσ hg x e]
 let φ:E n → ℂ:=fun w=>(moll (E n) σ (x+shift • e - w):ℂ)
 have hφ_cd:ContDiff ℝ ∞ φ :=
   Complex.ofRealCLM.contDiff.comp ((p14 σ).comp (contDiff_const.sub contDiff_id))
 have hφ_sub:tsupport φ ⊆ closedBall (x+shift • e) σ:=by
   refine closure_minimal ?_ Metric.isClosed_closedBall
   intro w hw
   have h1:=p17 hσ
     (subset_closure fun (h0:moll (E n) σ (x+shift • e - w)=0)=>hw (by simp [φ,h0]))
   rw [mem_closedBall,dist_zero_right,← dist_eq_norm,dist_comm] at h1
   exact h1
 have hφ_cs:HasCompactSupport φ :=
   (isCompact_closedBall (x+shift • e) σ).of_isClosed_subset (icT _) hφ_sub
 rw [hweak φ hφ_cd hφ_cs (hφ_sub.trans hx),neg_neg]
 unfold h_108 p32
 have hshift:=integral_add_right_eq_self (μ:=(volume:Measure (E n)))
   (fun z:E n=>(moll (E n) σ (x - z):ℂ)*h (z+shift • e)) (-shift • e)
 rw [← hshift]
 refine iCA (evA fun y=>?_)
 have heq:x - (y + -shift • e)=x+shift • e - y:=by rw [neg_smul]; abel
 have hy:y + -shift • e+shift • e=y:=by rw [neg_smul,add_assoc,neg_add_cancel,add_zero]
 dsimp only; rw [heq,hy,mul_comm]
theorem h_116 (e:E n) (c:ℝ) {f:E n → ℂ}
   (hfm:Measurable f) (hf:MemLp f 2 (volume:Measure (E n))) :
   Tendsto (fun δ:ℝ=>eLpNorm (fun y=>h_108 e (c * δ) (δ / 4) f y - f y) 2
     (volume:Measure (E n))) (𝓝[>] 0) (𝓝 0):=by
 have hcont:Continuous (fun δ:ℝ =>
     Lp.compMeasurePreserving (fun y:E n=>y+(c * δ) • e)
       (mpAR volume ((c * δ) • e)) (hf.toLp f)):=by
   let g:ℝ → C(E n,E n):=fun δ=>⟨fun y=>y+(c * δ) • e,continuous_id.add continuous_const⟩
   have hg:Continuous g:=ContinuousMap.continuous_of_continuous_uncurry _
     (continuous_snd.add ((continuous_const.mul continuous_fst).smul continuous_const))
   exact continuous_const.compMeasurePreservingLp hg
     (fun δ=>mpAR volume ((c * δ) • e)) (by norm_num)
 have ht1:Tendsto (fun δ:ℝ =>
     eLpNorm (fun y:E n=>f (y+(c * δ) • e) - f y) 2 (volume:Measure (E n)))
     (𝓝[>] 0) (𝓝 0):=by
   have h0:Tendsto (fun δ:ℝ =>
       ‖Lp.compMeasurePreserving (fun y:E n=>y+(c * δ) • e)
         (mpAR volume ((c * δ) • e)) (hf.toLp f) - hf.toLp f‖)
       (𝓝 0) (𝓝 0):=by
     have h1:=(hcont.sub (continuous_const (y:=hf.toLp f))).norm.continuousAt (x:=0)
     have hzero:Lp.compMeasurePreserving (fun y:E n=>y+(c*(0:ℝ)) • e)
         (mpAR volume ((c*(0:ℝ)) • e)) (hf.toLp f)=hf.toLp f:=by
       apply Lp.ext
       refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
       exact evA fun y=>by simp
     have h1':=h1.tendsto
     simpa only [Pi.sub_apply,hzero,sub_self,norm_zero] using h1'
   have h0':=h0.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
   have hof:=(ENNReal.continuous_ofReal.tendsto 0).comp h0'
   rw [ENNReal.ofReal_zero] at hof
   refine hof.congr fun δ=>?_
   let gLp:=Lp.compMeasurePreserving (fun y:E n=>y+(c * δ) • e)
     (mpAR volume ((c * δ) • e)) (hf.toLp f) - hf.toLp f
   have hae:(⇑gLp:E n → ℂ) =ᵐ[volume] fun y=>f (y+(c * δ) • e) - f y:=by
     filter_upwards [Lp.coeFn_sub
       (Lp.compMeasurePreserving (fun y:E n=>y+(c * δ) • e)
         (mpAR volume ((c * δ) • e)) (hf.toLp f)) (hf.toLp f),
       Lp.coeFn_compMeasurePreserving (hf.toLp f)
         (mpAR volume ((c * δ) • e)),
       (mpAR volume ((c * δ) • e)).quasiMeasurePreserving.ae_eq_comp
         hf.coeFn_toLp,hf.coeFn_toLp] with y h1 h2 h3 h4
     change (hf.toLp f) (y+(c * δ) • e)=f (y+(c * δ) • e) at h3
     rw [h1,Pi.sub_apply,h2,Function.comp_apply,h3,h4]
   change ofReal ‖gLp‖ = _
   rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.memLp gLp).eLpNorm_ne_top,eLpNorm_congr_ae hae]
 have ht2:Tendsto (fun δ:ℝ =>
     eLpNorm (fun y:E n=>p22 (ContinuousLinearMap.id ℝ (E n)) (moll (E n) (δ / 4)) f y - f y)
       2 (volume:Measure (E n))) (𝓝[>] 0) (𝓝 0):=by
   have hdiv:Tendsto (fun δ:ℝ=>δ / 4) (𝓝[>] 0) (𝓝[>] 0):=by
     have ht0:Tendsto (fun δ:ℝ=>δ / 4) (𝓝[>] 0) (𝓝 0):=by
       simpa using ((continuous_id.div_const (4:ℝ)).continuousAt (x:=0)).tendsto.mono_left
         (nhdsWithin_le_nhds (s:=Ioi 0))
     refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0 ?_
     filter_upwards [self_mem_nhdsWithin] with δ hδ
     exact div_pos (Set.mem_Ioi.mp hδ) (by norm_num)
   exact (p28 (ContinuousLinearMap.id ℝ (E n)) hfm hf).comp hdiv
 have hsum:Tendsto (fun δ:ℝ =>
     eLpNorm (fun y:E n=>f (y+(c * δ) • e) - f y) 2 (volume:Measure (E n)) +
     eLpNorm (fun y:E n=>p22 (ContinuousLinearMap.id ℝ (E n)) (moll (E n) (δ / 4)) f y - f y)
       2 (volume:Measure (E n))) (𝓝[>] 0) (𝓝 0):=by
   simpa using ht1.add ht2
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
   (evA fun _=>bot_le) ?_
 filter_upwards [self_mem_nhdsWithin] with δ hδ
 have hσ:0 < δ / 4:=div_pos hδ (by norm_num)
 have h1:(fun y:E n=>h_108 e (c * δ) (δ / 4) f y - f y) =
     (fun y:E n=>h_108 e (c * δ) (δ / 4) f y -
       p22 (ContinuousLinearMap.id ℝ (E n)) (moll (E n) (δ / 4)) f y) +
     (fun y:E n=>p22 (ContinuousLinearMap.id ℝ (E n)) (moll (E n) (δ / 4)) f y - f y):=by
   funext y; simp
 have hsub_ae:(fun y:E n=>h_108 e (c * δ) (δ / 4) f y -
       p22 (ContinuousLinearMap.id ℝ (E n)) (moll (E n) (δ / 4)) f y) =ᵐ[volume]
     p22 (ContinuousLinearMap.id ℝ (E n)) (moll (E n) (δ / 4)) (fun z=>f (z+(c * δ) • e) - f z):=by
   have hsh_lp:MemLp (fun z:E n=>f (z+(c * δ) • e)) 2 volume :=
     hf.comp_measurePreserving (mpAR volume ((c * δ) • e))
   have hae1:=p27 (ContinuousLinearMap.id ℝ (E n)) (p15 hσ)
     (p14 (δ / 4)).continuous.measurable (p19 hσ)
     (hfm.comp (measurable_id.add measurable_const)) hsh_lp
   have hae2:=p27 (ContinuousLinearMap.id ℝ (E n)) (p15 hσ)
     (p14 (δ / 4)).continuous.measurable (p19 hσ) hfm hf
   filter_upwards [hae1,hae2] with y hy1 hy2
   have hy1':Integrable (fun t:E n =>
       (moll (E n) (δ / 4) t:ℂ)*f (y - (ContinuousLinearMap.id ℝ (E n)) t+(c * δ) • e)) volume:=hy1
   change h_108 e (c * δ) (δ / 4) f y -
       p22 (ContinuousLinearMap.id ℝ (E n)) (moll (E n) (δ / 4)) f y = _
   rw [h_108,p34,p22,p22,p22,← integral_sub hy1' hy2]
   refine iCA (evA fun t=>by ring)
 have hsh_m:Measurable (fun z:E n=>f (z+(c * δ) • e) - f z) :=
   (hfm.comp (measurable_id.add measurable_const)).sub hfm
 have hsh_lp2:MemLp (fun z:E n=>f (z+(c * δ) • e) - f z) 2 volume :=
   (hf.comp_measurePreserving (mpAR volume ((c * δ) • e))).sub hf
 have hsc1:=p26 (ContinuousLinearMap.id ℝ (E n)) (p15 hσ)
   (p14 (δ / 4)).continuous.measurable (p19 hσ) hsh_m hsh_lp2
 rw [p20 hσ,ENNReal.ofReal_one,one_mul] at hsc1
 have hsc2:=(p26 (ContinuousLinearMap.id ℝ (E n)) (p15 hσ)
   (p14 (δ / 4)).continuous.measurable (p19 hσ) hfm hf).1
 rw [h1]
 refine (eLpNorm_add_le (hsc1.1.ae_eq hsub_ae.symm).aestronglyMeasurable
   (hsc2.sub hf).aestronglyMeasurable (by norm_num)).trans ?_
 refine add_le_add ?_ le_rfl
 rw [eLpNorm_congr_ae hsub_ae]
 exact hsc1.2
end NormalMoll

section BoundaryWeak
open Filter
open scoped Topology
theorem h_117 {r:E n → ℝ} (hr:ContDiff ℝ ∞ r) {e:E n} (he:‖e‖ = 1) (x:E n) :
   (fderiv ℝ (p80 r e) x).det=fderiv ℝ r x e:=by
 let b:=stdOrthonormalBasis ℝ (Tan e)
 let d:=Module.finrank ℝ (Tan e)
 let bEq:(Fin (d+1) → ℝ) ≃ₗ[ℝ] E n :=
   { toFun:=fun c=>(b.repr.symm (WithLp.toLp 2 (fun i:Fin d=>c i.succ))).val+c 0 • e
     invFun:=fun v=>Fin.cons ⟪e,v⟫_ℝ (fun i:Fin d=>b.repr ⟨p74 e v,p77 he v⟩ i)
     map_add':=fun c₁ c₂=>by
       have h1:WithLp.toLp 2 (fun i:Fin d=>(c₁ + c₂) i.succ) =
           WithLp.toLp 2 (fun i:Fin d=>c₁ i.succ)+WithLp.toLp 2 (fun i:Fin d=>c₂ i.succ):=rfl
       rw [h1,map_add,Submodule.coe_add,Pi.add_apply,add_smul]; abel
     map_smul':=fun s c=>by
       have h1:WithLp.toLp 2 (fun i:Fin d=>(s • c) i.succ) =
           s • WithLp.toLp 2 (fun i:Fin d=>c i.succ):=rfl
       rw [h1,map_smul,Submodule.coe_smul,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,
         smul_add,smul_smul]
     left_inv:=fun c=>by
       funext o
       refine Fin.cases ?_ ?_ o
       · simp only [Fin.cons_zero,inner_add_right,p78,zero_add,inner_smul_right,
           real_inner_self_eq_norm_sq,he,one_pow,mul_one]
       · intro i
         have htp:(⟨p74 e ((b.repr.symm (WithLp.toLp 2 fun j:Fin d=>c j.succ)).val+c 0 • e),
             p77 he _⟩:Tan e)=b.repr.symm (WithLp.toLp 2 fun j:Fin d=>c j.succ):=by
           apply Subtype.ext
           change p74 e _ = _
           rw [map_add,map_smul,p79,p75,real_inner_self_eq_norm_sq,he,one_pow,
             one_smul,sub_self,smul_zero,add_zero]
         simp only [Fin.cons_succ,htp,LinearIsometryEquiv.apply_symm_apply,WithLp.ofLp_toLp]
     right_inv:=fun v=>by
       have h1:WithLp.toLp 2 (fun i:Fin d=>b.repr ⟨p74 e v,p77 he v⟩ i) =
           b.repr ⟨p74 e v,p77 he v⟩:=rfl
       simp only [Fin.cons_succ,Fin.cons_zero,h1,LinearIsometryEquiv.symm_apply_apply]
       change p74 e v+⟪e,v⟫_ℝ • e=v
       rw [p75,sub_add_cancel] }
 let B:Module.Basis (Fin (d+1)) ℝ (E n):=Module.Basis.ofEquivFun bEq.symm
 have hB_apply (o:Fin (d+1)):B o=bEq (Pi.single o 1):=by
   apply bEq.symm.injective
   have h1:bEq.symm (B o)=(B.repr (B o):Fin (d+1) → ℝ):=rfl
   rw [h1,B.repr_self,LinearEquiv.symm_apply_apply]
   funext j; simp [Finsupp.single_apply,Pi.single_apply,eq_comm]
 have hB0:B 0=e:=by
   rw [hB_apply]
   have h0:WithLp.toLp 2 (fun i:Fin d=>(Pi.single 0 (1:ℝ):Fin (d+1) → ℝ) i.succ)=0:=by
     apply PiLp.ext; intro i
     simp only [PiLp.zero_apply,Pi.single_apply,Fin.succ_ne_zero,↓reduceIte]
   change (b.repr.symm (WithLp.toLp 2 fun i:Fin d=>(Pi.single 0 (1:ℝ):Fin (d+1) → ℝ) i.succ)).val +
     (Pi.single 0 (1:ℝ):Fin (d+1) → ℝ) 0 • e=e
   rw [h0]; simp
 have hBs (i:Fin d):B i.succ=(b i).val:=by
   rw [hB_apply]
   have h0:(Pi.single i.succ (1:ℝ):Fin (d+1) → ℝ) 0=0:=by simp [(Fin.succ_ne_zero i).symm]
   have h1:WithLp.toLp 2 (fun j:Fin d=>(Pi.single i.succ (1:ℝ):Fin (d+1) → ℝ) j.succ) =
       EuclideanSpace.single i 1:=by
     apply PiLp.ext; intro j
     by_cases hij:j=i <;> simp [hij]
   change (b.repr.symm (WithLp.toLp 2 fun j:Fin d=>(Pi.single i.succ (1:ℝ):Fin (d+1) → ℝ) j.succ)).val +
     (Pi.single i.succ (1:ℝ):Fin (d+1) → ℝ) 0 • e=(b i).val
   rw [h0,h1]; simp [b.repr_symm_single]
 let L:E n →ₗ[ℝ] E n:=(fderiv ℝ (p80 r e) x).toLinearMap
 have hL0:L (B 0)=fderiv ℝ r x e • B 0:=by
   rw [hB0]; change fderiv ℝ (p80 r e) x e = _
   rw [p84 hr,p75,real_inner_self_eq_norm_sq,he,one_pow,one_smul,sub_self,zero_add]
 have hLs (j:Fin d):L (B j.succ)=B j.succ+fderiv ℝ r x (b j).val • B 0:=by
   rw [hBs,hB0]; change fderiv ℝ (p80 r e) x (b j).val = _
   rw [p84 hr,p79]
 let M:Matrix (Fin (d+1)) (Fin (d+1)) ℝ:=LinearMap.toMatrix B B L
 have hM0 (o:Fin (d+1)):M o 0=if o=0 then fderiv ℝ r x e else 0:=by
   change (LinearMap.toMatrix B B L) o 0 = _
   rw [LinearMap.toMatrix_apply,hL0,map_smul,B.repr_self,Finsupp.smul_apply,
     Finsupp.single_apply,smul_eq_mul]
   by_cases ho:o=0 <;> simp [ho,eq_comm]
 have hMs (o:Fin (d+1)) (j:Fin d) :
     M o j.succ=(if o=j.succ then 1 else 0)+(if o=0 then fderiv ℝ r x (b j).val else 0):=by
   change (LinearMap.toMatrix B B L) o j.succ = _
   rw [LinearMap.toMatrix_apply,hLs,map_add,map_smul,B.repr_self,B.repr_self,
     Finsupp.add_apply,Finsupp.smul_apply,Finsupp.single_apply,Finsupp.single_apply,smul_eq_mul]
   by_cases h1:o=j.succ <;> by_cases h2:o=0 <;> simp [h1,h2,eq_comm]
 have htri:M.BlockTriangular id:=by
   intro r' c' hlt
   change c' < r' at hlt
   revert hlt
   refine Fin.cases ?_ ?_ c'
   · intro hlt
     have hne:r' ≠ 0:=ne_of_gt hlt
     simp [hM0,hne]
   · intro j hlt
     have hne1:r' ≠ j.succ:=ne_of_gt hlt
     have hne2:r' ≠ 0:=ne_of_gt ((Fin.zero_le j.succ).trans_lt hlt)
     simp [hMs,hne1,hne2]
 change LinearMap.det L=fderiv ℝ r x e
 rw [← LinearMap.det_toMatrix B L]
 change M.det=fderiv ℝ r x e
 rw [Matrix.det_of_isUpperTriangular htri,Fin.prod_univ_succ]
 simp [hM0,hMs,Fin.succ_ne_zero]
def h_118 (v:E n):E n:=WithLp.toLp 2 fun j=>conj (v j)
theorem h_119 (v:E n):h_118 (h_118 v)=v:=by
 apply PiLp.ext; intro j; simp [h_118]
theorem h_120 (v:E n) (a:Idx n → ℂ) (L:Idx n) :
   conj (p58 v a L)=p58 (h_118 v) (fun J=>conj (a J)) L:=by
 have hext (w:E n) (b:Idx n → ℂ) (K:Idx n) :
     conj (p52 w b K)=p52 (h_118 w) (fun J=>conj (b J)) K:=by
   simp only [p52,map_sum,map_mul,h_118,WithLp.ofLp_toLp]
   refine fSC fun i _=>?_
   unfold p48; split <;> simp [sign_conj]
 have hint (w:E n) (b:Idx n → ℂ) (K:Idx n) :
     conj (p53 w b K)=p53 (h_118 w) (fun J=>conj (b J)) K:=by
   simp only [p53,map_sum,map_mul,starRingEnd_self_apply,h_118,WithLp.ofLp_toLp]
   refine fSC fun i _=>?_
   unfold p49; split <;> simp [sign_conj]
 simp only [p58,map_sub,map_mul,map_ofNat,hext]
 congr 2; congr 1; funext K; exact hint v a K
theorem h_121 (v:E n) (a b:Idx n → ℂ) :
   ∑ L,p58 v a L*b L=∑ L,a L*p58 (h_118 v) b L:=by
 have h:=congrArg (starRingEnd ℂ) (p59 v a (fun J=>conj (b J)))
 simp only [map_sum,map_mul,starRingEnd_self_apply,h_120,h_119] at h
 exact h
def tanDz (e:E n) (j:Fin n) (f:E n → ℂ) (y:E n):ℂ :=
 (fderiv ℝ f y (p74 e (EuclideanSpace.single j 1)) -
   Complex.I*fderiv ℝ f y (p74 e (EuclideanSpace.single j Complex.I))) / 2
theorem h_123 {r:E n → ℝ} (hr:ContDiff ℝ ∞ r) (e:E n) (j:Fin n)
   {f:E n → ℂ} (hf:ContDiff ℝ ∞ f) (x:E n) :
   dz j (f ∘ p80 r e) x =
     tanDz e j f (p80 r e x)+conj (p69 r x j)*p88 e f (p80 r e x):=by
 have hd (v:E n):fderiv ℝ (f ∘ p80 r e) x v =
     fderiv ℝ f (p80 r e x) (p74 e v) +
       (fderiv ℝ r x v:ℂ)*fderiv ℝ f (p80 r e x) e:=by
   rw [fderiv_comp x (hf.differentiable (by simp) _) ((p81 hr e).differentiable (by simp) x),
     ContinuousLinearMap.comp_apply,p84 hr,map_add,map_smul,Complex.real_smul]
 rw [dz_apply (hf.comp (p81 hr e)),hd,hd,tanDz,p88,p71 hr]
 simp only [map_div₀,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat]
 ring
structure WeakHalf (e:E n) (W:Set (E n)) (P:Idx n → Idx n → ℂ)
   (m:ℕ) (v:Fin m → Tan e) (A:Fin m → Idx n → Idx n → E n → ℂ)
   (B:Idx n → Idx n → E n → ℂ) (w g:Form n):Prop where
 w_meas:∀ J,Measurable (w J)
 w_lp:∀ J,MemLp (w J) 2 (volume:Measure (E n))
 g_meas:∀ L,Measurable (g L)
 g_lp:∀ L,MemLp (g L) 2 (volume:Measure (E n))
 eq:∀ ψ:Form n,(∀ L,ContDiff ℝ ∞ (ψ L)) → (∀ L,HasCompactSupport (ψ L)) →
   (∀ L,tsupport (ψ L) ⊆ W) →
   (∑ L,∫ y:E n,
     ((∑ J,P L J*w J y)*fderiv ℝ (ψ L) y e +
      (∑ p:Fin m,∑ J,A p L J y*w J y*fderiv ℝ (ψ L) y (v p).val) +
      ∑ J,B L J y*w J y * ψ L y)) =
   ∑ L,∫ y:E n,g L y * ψ L y
theorem h_124 {α:Type} [MeasurableSpace α] (μ:Measure α)
   {ι:Type} (I:Finset ι) (f:ι → α → ℂ)
   (hf:∀ i ∈ I,AEStronglyMeasurable (f i) μ) :
   eLpNorm (fun y=>∑ i ∈ I,f i y) 2 μ ≤ ∑ i ∈ I,eLpNorm (f i) 2 μ:=by
 classical
 induction I using Finset.induction_on with
 | empty=>simp
 | insert a s ha ih =>
   have h1:(fun y=>∑ i ∈ insert a s,f i y)=(f a+fun y=>∑ i ∈ s,f i y):=by
     funext y; simp [Finset.sum_insert ha]
   rw [h1,Finset.sum_insert ha]
   have hsm:AEStronglyMeasurable (fun y=>∑ i ∈ s,f i y) μ :=
     Finset.aestronglyMeasurable_fun_sum s fun i hi=>hf i (Finset.mem_insert_of_mem hi)
   exact (eLpNorm_add_le (hf a (Finset.mem_insert_self a s)) hsm (by norm_num)).trans
     (add_le_add le_rfl (ih fun i hi=>hf i (Finset.mem_insert_of_mem hi)))
theorem h_125 {s t:Set (E n)} {ε:ℝ} (h:s ⊆ t) :
   cthickening ε s ⊆ cthickening ε t:=by
 intro x hx
 rw [mem_cthickening_iff] at hx ⊢
 exact (Metric.infEDist_anti h).trans hx
theorem h_126 (e:E n) (P:Idx n → Idx n → ℂ)
   (m:ℕ) (v:Fin m → Tan e) (A:Fin m → Idx n → Idx n → E n → ℂ)
   (B:Idx n → Idx n → E n → ℂ)
   (hA:∀ p L J,ContDiff ℝ ∞ (A p L J) ∧ HasCompactSupport (A p L J))
   (hB:∀ L J,ContDiff ℝ ∞ (B L J) ∧ HasCompactSupport (B L J)) :
   ∃ C:ℝ,0 ≤ C ∧ ∀ {W W₀:Set (E n)} {w g:Form n} {ε:ℝ},
     0 < ε → (∀ f:E n → ℂ,HasCompactSupport f → tsupport f ⊆ W₀ → tsupport (p91 e ε f) ⊆ W) →
     WeakHalf e W P m v A B w g →
     ∃ gε:Form n,WeakHalf e W₀ P m v A B (fun J=>p91 e ε (w J)) gε ∧
       ∀ L,(eLpNorm (gε L) 2 (volume:Measure (E n))).toReal ≤
         (eLpNorm (g L) 2 (volume:Measure (E n))).toReal +
           C * ∑ J,(eLpNorm (w J) 2 (volume:Measure (E n))).toReal:=by
 have hCA (p:Fin m) (L J:Idx n):=h_106 e (hA p L J).1 (hA p L J).2 (v p)
 choose CA hCA0 hCA_bd using hCA
 have hCB (L J:Idx n):∃ M:ℝ,0 ≤ M ∧ ∀ y:E n,‖B L J y‖ ≤ M:=by
   obtain ⟨M,hM⟩:=(hB L J).2.isCompact.exists_bound_of_continuousOn (hB L J).1.continuous.continuousOn
   refine ⟨max M 0,le_max_right _ _,fun y=>?_⟩
   by_cases hy:y ∈ tsupport (B L J)
   · exact (hM y hy).trans (le_max_left _ _)
   · rw [zNT hy,norm_zero]; exact le_max_right _ _
 choose CB hCB0 hCB_bd using hCB
 have hMA (p:Fin m) (L J:Idx n):∃ M:ℝ,0 ≤ M ∧ ∀ y:E n,‖A p L J y‖ ≤ M:=by
   obtain ⟨M,hM⟩:=(hA p L J).2.isCompact.exists_bound_of_continuousOn (hA p L J).1.continuous.continuousOn
   refine ⟨max M 0,le_max_right _ _,fun y=>?_⟩
   by_cases hy:y ∈ tsupport (A p L J)
   · exact (hM y hy).trans (le_max_left _ _)
   · rw [zNT hy,norm_zero]; exact le_max_right _ _
 choose MA hMA0 hMA_bd using hMA
 let C:ℝ:=∑ L:Idx n,∑ J:Idx n,((∑ p:Fin m,CA p L J)+2*CB L J)
 have hC0:0 ≤ C:=sum_nonneg fun L _=>sum_nonneg fun J _ =>
   add_nonneg (sum_nonneg fun p _=>hCA0 p L J) (mul_nonneg (by norm_num) (hCB0 L J))
 refine ⟨C,hC0,fun {W W₀ w g ε} hε hW hw=>?_⟩
 let gε:Form n:=fun L y =>
   p91 e ε (g L) y +
     (∑ p:Fin m,∑ J,h_103 e ε (A p L J) (v p) (w J) y) +
     ∑ J,(B L J y*p91 e ε (w J) y - p91 e ε (fun z=>B L J z*w J z) y)
 have hwε_lp (J:Idx n):=p93 e hε (hw.w_meas J) (hw.w_lp J)
 have hgε_0 (L:Idx n):=p93 e hε (hw.g_meas L) (hw.g_lp L)
 have hBw_m (L J:Idx n):Measurable (fun z=>B L J z*w J z) :=
   (hB L J).1.continuous.measurable.mul (hw.w_meas J)
 have hBw_lp (L J:Idx n):MemLp (fun z=>B L J z*w J z) 2 volume :=
   (hw.w_lp J).of_le_mul (c:=CB L J) (hBw_m L J).aestronglyMeasurable
     (evA fun y=>by
       rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCB_bd L J y) (nNN _))
 have htermB_lp (L J:Idx n) :
     MemLp (fun y=>B L J y*p91 e ε (w J) y - p91 e ε (fun z=>B L J z*w J z) y) 2 volume ∧
     eLpNorm (fun y=>B L J y*p91 e ε (w J) y - p91 e ε (fun z=>B L J z*w J z) y) 2 volume ≤
       ofReal (2*CB L J)*eLpNorm (w J) 2 volume:=by
   have h1:MemLp (fun y=>B L J y*p91 e ε (w J) y) 2 volume :=
     (hwε_lp J).1.of_le_mul (c:=CB L J)
       ((hB L J).1.continuous.measurable.aestronglyMeasurable.mul (hwε_lp J).1.aestronglyMeasurable)
       (evA fun y=>by
         rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCB_bd L J y) (nNN _))
   have h2:=p93 e hε (hBw_m L J) (hBw_lp L J)
   refine ⟨h1.sub h2.1,?_⟩
   refine (eLpNorm_sub_le h1.aestronglyMeasurable h2.1.aestronglyMeasurable (by norm_num)).trans ?_
   have hb1:eLpNorm (fun y=>B L J y*p91 e ε (w J) y) 2 volume ≤
       ofReal (CB L J)*eLpNorm (w J) 2 volume:=by
     have hle:eLpNorm (fun y=>B L J y*p91 e ε (w J) y) 2 volume ≤
         eLpNorm (CB L J • fun y=>‖p91 e ε (w J) y‖) 2 volume :=
       eLpNorm_mono_real fun y=>by
         rw [Pi.smul_apply,smul_eq_mul,norm_mul]; exact mul_le_mul_of_nonneg_right (hCB_bd L J y) (nNN _)
     refine hle.trans ?_
     rw [eLpNorm_const_smul,eLpNorm_norm,show ‖CB L J‖ₑ = ofReal (CB L J) by
       rw [← ofReal_norm,Real.norm_of_nonneg (hCB0 L J)]]
     exact mul_le_mul_of_nonneg_left (hwε_lp J).2 bot_le
   have hb2:eLpNorm (p91 e ε (fun z=>B L J z*w J z)) 2 volume ≤
       ofReal (CB L J)*eLpNorm (w J) 2 volume:=by
     refine h2.2.trans ?_
     have hle:eLpNorm (fun z=>B L J z*w J z) 2 volume ≤
         eLpNorm (CB L J • fun z=>‖w J z‖) 2 volume :=
       eLpNorm_mono_real fun z=>by
         rw [Pi.smul_apply,smul_eq_mul,norm_mul]; exact mul_le_mul_of_nonneg_right (hCB_bd L J z) (nNN _)
     refine hle.trans_eq ?_
     rw [eLpNorm_const_smul,eLpNorm_norm,show ‖CB L J‖ₑ = ofReal (CB L J) by
       rw [← ofReal_norm,Real.norm_of_nonneg (hCB0 L J)]]
   calc eLpNorm (fun y=>B L J y*p91 e ε (w J) y) 2 volume +
         eLpNorm (p91 e ε (fun z=>B L J z*w J z)) 2 volume
       ≤ ofReal (CB L J)*eLpNorm (w J) 2 volume +
         ofReal (CB L J)*eLpNorm (w J) 2 volume:=add_le_add hb1 hb2
     _ = ofReal (2*CB L J)*eLpNorm (w J) 2 volume:=by
         rw [two_mul,ofReal_add (hCB0 L J) (hCB0 L J),add_mul]
 have hcomm_lp (p:Fin m) (L J:Idx n):=hCA_bd p L J hε (hw.w_meas J) (hw.w_lp J)
 have hgε_lp (L:Idx n):MemLp (gε L) 2 volume:=by
   refine ((hgε_0 L).1.add ?_).add ?_
   · exact memLp_finsetSum _ fun p _=>memLp_finsetSum _ fun J _=>(hcomm_lp p L J).1
   · exact memLp_finsetSum _ fun J _=>(htermB_lp L J).1
 let gεm:Form n:=fun L=>(hgε_lp L).aestronglyMeasurable.mk (gε L)
 have hgεm_ae (L:Idx n):gε L =ᵐ[volume] gεm L:=(hgε_lp L).aestronglyMeasurable.ae_eq_mk
 have hgεm_meas (L:Idx n):Measurable (gεm L) :=
   (hgε_lp L).aestronglyMeasurable.stronglyMeasurable_mk.measurable
 have hgεm_lp (L:Idx n):MemLp (gεm L) 2 volume:=(hgε_lp L).ae_eq (hgεm_ae L)
 have hwε_meas (J:Idx n):Measurable (p91 e ε (w J)):=by
   have hj:StronglyMeasurable (fun p:E n × Tan e=>(moll (Tan e) ε p.2:ℂ)*w J (p.1 - p.2.val)) :=
     ((Complex.continuous_ofReal.measurable.comp ((p14 ε).continuous.measurable.comp measurable_snd)).mul
       ((hw.w_meas J).comp (measurable_fst.sub ((p90 e).continuous.measurable.comp measurable_snd)))).stronglyMeasurable
   exact hj.integral_prod_right.measurable
 refine ⟨gεm,⟨hwε_meas,fun J=>(hwε_lp J).1,hgεm_meas,hgεm_lp,?_⟩,?_⟩
 · intro ψ hψ_cd hψ_cs hψ_sub
   let ψε:Form n:=fun L=>p91 e ε (ψ L)
   have hψε_cd (L:Idx n):ContDiff ℝ ∞ (ψε L):=p94 e hε (hψ_cd L)
   have hψε_cs (L:Idx n):HasCompactSupport (ψε L):=p96 e hε (hψ_cs L)
   have hψε_sub (L:Idx n):tsupport (ψε L) ⊆ W:=hW (ψ L) (hψ_cs L) (hψ_sub L)
   have heq:=hw.eq ψε hψε_cd hψε_cs hψε_sub
   have hψ_lp (L:Idx n):MemLp (ψ L) 2 volume :=
     (hψ_cd L).continuous.memLp_of_hasCompactSupport (hψ_cs L)
   have hsub_eq (L:Idx n) :
       (∫ y:E n,((∑ J,P L J*p91 e ε (w J) y)*fderiv ℝ (ψ L) y e +
         (∑ p:Fin m,∑ J,A p L J y*p91 e ε (w J) y*fderiv ℝ (ψ L) y (v p).val) +
         ∑ J,B L J y*p91 e ε (w J) y * ψ L y)) -
       (∫ y:E n,((∑ J,P L J*w J y)*fderiv ℝ (ψε L) y e +
         (∑ p:Fin m,∑ J,A p L J y*w J y*fderiv ℝ (ψε L) y (v p).val) +
         ∑ J,B L J y*w J y * ψε L y)) =
       ∫ y:E n,(gε L y - p91 e ε (g L) y) * ψ L y:=by
     have hD_lp (u:E n):MemLp (fun y=>fderiv ℝ (ψ L) y u) 2 volume :=
       ((hψ_cd L).continuous_fderiv (by simp) |>.clm_apply continuous_const).memLp_of_hasCompactSupport
         ((hψ_cs L).fderiv_apply ℝ u)
     have hDε_lp (u:E n):MemLp (fun y=>fderiv ℝ (ψε L) y u) 2 volume :=
       ((hψε_cd L).continuous_fderiv (by simp) |>.clm_apply continuous_const).memLp_of_hasCompactSupport
         ((hψε_cs L).fderiv_apply ℝ u)
     have hψε_lp:MemLp (ψε L) 2 volume :=
       (hψε_cd L).continuous.memLp_of_hasCompactSupport (hψε_cs L)
     have hAw_lp (p:Fin m) (J:Idx n):MemLp (fun y=>A p L J y*w J y) 2 volume :=
       (hw.w_lp J).of_le_mul (c:=MA p L J)
         ((hA p L J).1.continuous.measurable.aestronglyMeasurable.mul (hw.w_lp J).aestronglyMeasurable)
         (evA fun y=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMA_bd p L J y) (nNN _))
     have hAwε_lp (p:Fin m) (J:Idx n):MemLp (fun y=>A p L J y*p91 e ε (w J) y) 2 volume :=
       (hwε_lp J).1.of_le_mul (c:=MA p L J)
         ((hA p L J).1.continuous.measurable.aestronglyMeasurable.mul (hwε_lp J).1.aestronglyMeasurable)
         (evA fun y=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMA_bd p L J y) (nNN _))
     have hBwε_lp (J:Idx n):MemLp (fun y=>B L J y*p91 e ε (w J) y) 2 volume :=
       (hwε_lp J).1.of_le_mul (c:=CB L J)
         ((hB L J).1.continuous.measurable.aestronglyMeasurable.mul (hwε_lp J).1.aestronglyMeasurable)
         (evA fun y=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCB_bd L J y) (nNN _))
     have hi1_lhs:Integrable (fun y=>(∑ J,P L J*p91 e ε (w J) y)*fderiv ℝ (ψ L) y e) volume :=
       (memLp_finsetSum _ fun J _=>(hwε_lp J).1.const_mul (P L J)).integrable_mul (hD_lp e)
     have hi2_lhs:Integrable (fun y=>∑ p:Fin m,∑ J,A p L J y*p91 e ε (w J) y*fderiv ℝ (ψ L) y (v p).val) volume :=
       iFS _ fun p _=>iFS _ fun J _=>(hAwε_lp p J).integrable_mul (hD_lp (v p).val)
     have hi3_lhs:Integrable (fun y=>∑ J,B L J y*p91 e ε (w J) y * ψ L y) volume :=
       iFS _ fun J _=>(hBwε_lp J).integrable_mul (hψ_lp L)
     have hi12_lhs:Integrable (fun y=>(∑ J,P L J*p91 e ε (w J) y)*fderiv ℝ (ψ L) y e +
         ∑ p:Fin m,∑ J,A p L J y*p91 e ε (w J) y*fderiv ℝ (ψ L) y (v p).val) volume:=hi1_lhs.add hi2_lhs
     have hi1_rhs:Integrable (fun y=>(∑ J,P L J*w J y)*fderiv ℝ (ψε L) y e) volume :=
       (memLp_finsetSum _ fun J _=>(hw.w_lp J).const_mul (P L J)).integrable_mul (hDε_lp e)
     have hi2_rhs:Integrable (fun y=>∑ p:Fin m,∑ J,A p L J y*w J y*fderiv ℝ (ψε L) y (v p).val) volume :=
       iFS _ fun p _=>iFS _ fun J _=>(hAw_lp p J).integrable_mul (hDε_lp (v p).val)
     have hi3_rhs:Integrable (fun y=>∑ J,B L J y*w J y * ψε L y) volume :=
       iFS _ fun J _=>(hBw_lp L J).integrable_mul hψε_lp
     have hi12_rhs:Integrable (fun y=>(∑ J,P L J*w J y)*fderiv ℝ (ψε L) y e +
         ∑ p:Fin m,∑ J,A p L J y*w J y*fderiv ℝ (ψε L) y (v p).val) volume:=hi1_rhs.add hi2_rhs
     rw [integral_add hi12_lhs hi3_lhs,integral_add hi1_lhs hi2_lhs,
       integral_add hi12_rhs hi3_rhs,integral_add hi1_rhs hi2_rhs]
     have hP_eq:(∫ y:E n,(∑ J,P L J*p91 e ε (w J) y)*fderiv ℝ (ψ L) y e) =
         ∫ y:E n,(∑ J,P L J*w J y)*fderiv ℝ (ψε L) y e:=by
       simp_rw [sum_mul,mul_assoc]
       rw [integral_finsetSum _ fun J _ =>
           (show Integrable (fun y=>p91 e ε (w J) y*fderiv ℝ (ψ L) y e) volume from
             (hwε_lp J).1.integrable_mul (hD_lp e)).const_mul (P L J),
         integral_finsetSum _ fun J _ =>
           (show Integrable (fun y=>w J y*fderiv ℝ (ψε L) y e) volume from
             (hw.w_lp J).integrable_mul (hDε_lp e)).const_mul (P L J)]
       refine fSC fun J _=>?_
       rw [integral_const_mul,integral_const_mul]
       congr 1
       have hd_eq (y:E n):fderiv ℝ (ψε L) y e=p91 e ε (fun z=>fderiv ℝ (ψ L) z e) y :=
         p97 e hε (hψ_cd L) (hψ_cs L) y e
       simp_rw [hd_eq]
       exact (p99 e hε (hw.w_meas J) (hw.w_lp J)
         ((hψ_cd L).continuous_fderiv (by simp) |>.clm_apply continuous_const)
         ((hψ_cs L).fderiv_apply ℝ e)).symm
     have hA_diff:(∫ y:E n,∑ p:Fin m,∑ J,A p L J y*p91 e ε (w J) y*fderiv ℝ (ψ L) y (v p).val) -
         (∫ y:E n,∑ p:Fin m,∑ J,A p L J y*w J y*fderiv ℝ (ψε L) y (v p).val) =
         ∑ p:Fin m,∑ J,∫ y:E n,h_103 e ε (A p L J) (v p) (w J) y * ψ L y:=by
       have hia1 (p:Fin m) (J:Idx n) :
           Integrable (fun y=>A p L J y*p91 e ε (w J) y*fderiv ℝ (ψ L) y (v p).val) volume :=
         (hAwε_lp p J).integrable_mul (hD_lp (v p).val)
       have hia2 (p:Fin m) (J:Idx n) :
           Integrable (fun y=>A p L J y*w J y*fderiv ℝ (ψε L) y (v p).val) volume :=
         (hAw_lp p J).integrable_mul (hDε_lp (v p).val)
       rw [integral_finsetSum _ fun p _=>iFS _ fun J _=>hia1 p J,
         integral_finsetSum _ fun p _=>iFS _ fun J _=>hia2 p J,
         ← sum_sub_distrib]
       refine fSC fun p _=>?_
       rw [integral_finsetSum _ fun J _=>hia1 p J,
         integral_finsetSum _ fun J _=>hia2 p J,
         ← sum_sub_distrib]
       refine fSC fun J _=>?_
       have hd_eq (y:E n):fderiv ℝ (ψε L) y (v p).val =
           p91 e ε (fun z=>fderiv ℝ (ψ L) z (v p).val) y :=
         p97 e hε (hψ_cd L) (hψ_cs L) y (v p).val
       simp_rw [hd_eq]
       exact h_107 e hε (hA p L J).1 (hA p L J).2 (v p) (hw.w_meas J) (hw.w_lp J) (hψ_cd L) (hψ_cs L)
     have hB_diff:(∫ y:E n,∑ J,B L J y*p91 e ε (w J) y * ψ L y) -
         (∫ y:E n,∑ J,B L J y*w J y * ψε L y) =
         ∑ J,∫ y:E n,(B L J y*p91 e ε (w J) y - p91 e ε (fun z=>B L J z*w J z) y) * ψ L y:=by
       have hib1 (J:Idx n):Integrable (fun y=>B L J y*p91 e ε (w J) y * ψ L y) volume :=
         (hBwε_lp J).integrable_mul (hψ_lp L)
       have hib2 (J:Idx n):Integrable (fun y=>B L J y*w J y * ψε L y) volume :=
         (hBw_lp L J).integrable_mul hψε_lp
       rw [integral_finsetSum _ fun J _=>hib1 J,
         integral_finsetSum _ fun J _=>hib2 J,
         ← sum_sub_distrib]
       refine fSC fun J _=>?_
       rw [p99 e hε (hBw_m L J) (hBw_lp L J) (hψ_cd L).continuous (hψ_cs L),
         ← integral_sub (hib1 J)
           (show Integrable (fun y=>p91 e ε (fun z=>B L J z*w J z) y * ψ L y) volume from
             (p93 e hε (hBw_m L J) (hBw_lp L J)).1.integrable_mul (hψ_lp L))]
       refine iCA (evA fun y=>by ring)
     have hcomb:(∫ y:E n,(gε L y - p91 e ε (g L) y) * ψ L y) =
         (∑ p:Fin m,∑ J,∫ y:E n,h_103 e ε (A p L J) (v p) (w J) y * ψ L y) +
         ∑ J,∫ y:E n,(B L J y*p91 e ε (w J) y - p91 e ε (fun z=>B L J z*w J z) y) * ψ L y:=by
       have h1:(fun y=>(gε L y - p91 e ε (g L) y) * ψ L y) =
           fun y=>(∑ p:Fin m,∑ J,h_103 e ε (A p L J) (v p) (w J) y * ψ L y) +
             ∑ J,(B L J y*p91 e ε (w J) y - p91 e ε (fun z=>B L J z*w J z) y) * ψ L y:=by
         funext y
         change ((p91 e ε (g L) y + ∑ p,∑ J,h_103 e ε (A p L J) (v p) (w J) y +
           ∑ J,(B L J y*p91 e ε (w J) y - p91 e ε (fun z=>B L J z*w J z) y)) -
           p91 e ε (g L) y) * ψ L y = _
         rw [add_assoc,add_sub_cancel_left,add_mul,sum_mul,sum_mul]
         congr 1; refine fSC fun p _=>sum_mul _ _ _
       have hic (p:Fin m) (J:Idx n) :
           Integrable (fun y=>h_103 e ε (A p L J) (v p) (w J) y * ψ L y) volume :=
         (hcomm_lp p L J).1.integrable_mul (hψ_lp L)
       have hib (J:Idx n) :
           Integrable (fun y=>(B L J y*p91 e ε (w J) y -
             p91 e ε (fun z=>B L J z*w J z) y) * ψ L y) volume :=
         (htermB_lp L J).1.integrable_mul (hψ_lp L)
       rw [h1,integral_add
           (iFS _ fun p _=>iFS _ fun J _=>hic p J)
           (iFS _ fun J _=>hib J),
         integral_finsetSum _ fun p _=>iFS _ fun J _=>hic p J,
         integral_finsetSum _ fun J _=>hib J]
       congr 1
       refine fSC fun p _=>integral_finsetSum _ fun J _=>hic p J
     rw [hcomb,← hA_diff,← hB_diff,hP_eq]; ring
   have hrhs_eq (L:Idx n):(∫ y:E n,g L y * ψε L y)=∫ y:E n,p91 e ε (g L) y * ψ L y :=
     p99 e hε (hw.g_meas L) (hw.g_lp L) (hψ_cd L).continuous (hψ_cs L)
   have hg_eq (L:Idx n):(∫ y:E n,gε L y * ψ L y)=∫ y:E n,gεm L y * ψ L y :=
     iCA ((hgεm_ae L).mono fun y hy=>by dsimp only; rw [hy])
   have hsum_diff:(∑ L,∫ y:E n,((∑ J,P L J*p91 e ε (w J) y)*fderiv ℝ (ψ L) y e +
       (∑ p:Fin m,∑ J,A p L J y*p91 e ε (w J) y*fderiv ℝ (ψ L) y (v p).val) +
       ∑ J,B L J y*p91 e ε (w J) y * ψ L y)) -
     (∑ L,∫ y:E n,((∑ J,P L J*w J y)*fderiv ℝ (ψε L) y e +
       (∑ p:Fin m,∑ J,A p L J y*w J y*fderiv ℝ (ψε L) y (v p).val) +
       ∑ J,B L J y*w J y * ψε L y)) =
     ∑ L,∫ y:E n,(gε L y - p91 e ε (g L) y) * ψ L y:=by
     rw [← sum_sub_distrib]
     exact fSC fun L _=>hsub_eq L
   rw [heq] at hsum_diff
   have hfin (L:Idx n):(∫ y:E n,(gε L y - p91 e ε (g L) y) * ψ L y) +
       (∫ y:E n,g L y * ψε L y)=∫ y:E n,gεm L y * ψ L y:=by
     have hi_sub:Integrable (fun y:E n=>(gε L y - p91 e ε (g L) y) * ψ L y) volume :=
       ((hgε_lp L).sub (hgε_0 L).1).integrable_mul (hψ_lp L)
     have hi_0:Integrable (fun y:E n=>p91 e ε (g L) y * ψ L y) volume :=
       (hgε_0 L).1.integrable_mul (hψ_lp L)
     rw [hrhs_eq L,← hg_eq L,← integral_add hi_sub hi_0]
     refine iCA (evA fun y=>by ring)
   have htot:=congrArg (· + ∑ L,∫ y:E n,g L y * ψε L y) hsum_diff
   simp only [sub_add_cancel,← sum_add_distrib] at htot
   exact htot.trans (fSC fun L _=>hfin L)
 · intro L
   rw [← eLpNorm_congr_ae (hgεm_ae L)]
   have hsm1:AEStronglyMeasurable (fun y=>∑ p:Fin m,∑ J,h_103 e ε (A p L J) (v p) (w J) y) volume :=
     Finset.aestronglyMeasurable_fun_sum _ fun p _ =>
       Finset.aestronglyMeasurable_fun_sum _ fun J _=>(hcomm_lp p L J).1.aestronglyMeasurable
   have hsm2:AEStronglyMeasurable (fun y=>∑ J,(B L J y*p91 e ε (w J) y - p91 e ε (fun z=>B L J z*w J z) y)) volume :=
     Finset.aestronglyMeasurable_fun_sum _ fun J _=>(htermB_lp L J).1.aestronglyMeasurable
   have hle1:eLpNorm (gε L) 2 volume ≤ eLpNorm (g L) 2 volume +
       ∑ J,ofReal ((∑ p:Fin m,CA p L J)+2*CB L J)*eLpNorm (w J) 2 volume:=by
     have h1:eLpNorm (gε L) 2 volume ≤ eLpNorm (p91 e ε (g L)) 2 volume +
         eLpNorm (fun y=>∑ p:Fin m,∑ J,h_103 e ε (A p L J) (v p) (w J) y) 2 volume +
         eLpNorm (fun y=>∑ J,(B L J y*p91 e ε (w J) y - p91 e ε (fun z=>B L J z*w J z) y)) 2 volume:=by
       refine (eLpNorm_add_le ((hgε_0 L).1.aestronglyMeasurable.add hsm1) hsm2 (by norm_num)).trans ?_
       exact add_le_add (eLpNorm_add_le (hgε_0 L).1.aestronglyMeasurable hsm1 (by norm_num)) le_rfl
     have h2:eLpNorm (fun y=>∑ p:Fin m,∑ J,h_103 e ε (A p L J) (v p) (w J) y) 2 volume ≤
         ∑ p:Fin m,∑ J,ofReal (CA p L J)*eLpNorm (w J) 2 volume:=by
       refine (h_124 volume _ _ fun p _ =>
         Finset.aestronglyMeasurable_fun_sum _ fun J _=>(hcomm_lp p L J).1.aestronglyMeasurable).trans ?_
       refine sum_le_sum fun p _=>?_
       exact (h_124 volume _ _ fun J _=>(hcomm_lp p L J).1.aestronglyMeasurable).trans
         (sum_le_sum fun J _=>(hcomm_lp p L J).2)
     have h3:eLpNorm (fun y=>∑ J,(B L J y*p91 e ε (w J) y - p91 e ε (fun z=>B L J z*w J z) y)) 2 volume ≤
         ∑ J,ofReal (2*CB L J)*eLpNorm (w J) 2 volume :=
       (h_124 volume _ _ fun J _=>(htermB_lp L J).1.aestronglyMeasurable).trans
         (sum_le_sum fun J _=>(htermB_lp L J).2)
     calc eLpNorm (gε L) 2 volume
         ≤ eLpNorm (g L) 2 volume +
           ((∑ p:Fin m,∑ J,ofReal (CA p L J)*eLpNorm (w J) 2 volume) +
             ∑ J,ofReal (2*CB L J)*eLpNorm (w J) 2 volume):=by
           rw [← add_assoc]; exact h1.trans (add_le_add (add_le_add (hgε_0 L).2 h2) h3)
       _ = eLpNorm (g L) 2 volume +
           ∑ J,ofReal ((∑ p:Fin m,CA p L J)+2*CB L J)*eLpNorm (w J) 2 volume:=by
           congr 1
           rw [sum_comm (f:=fun p J=>ofReal (CA p L J)*eLpNorm (w J) 2 volume),
             ← sum_add_distrib]
           refine fSC fun J _=>?_
           rw [← sum_mul,← add_mul,← ENNReal.ofReal_sum_of_nonneg (fun p _=>hCA0 p L J),
             ← ofReal_add (sum_nonneg fun p _=>hCA0 p L J) (mul_nonneg (by norm_num) (hCB0 L J))]
   have hfin_rhs:eLpNorm (g L) 2 volume +
       ∑ J,ofReal ((∑ p:Fin m,CA p L J)+2*CB L J)*eLpNorm (w J) 2 volume ≠ ⊤ :=
     ENNReal.add_ne_top.mpr ⟨(hw.g_lp L).eLpNorm_ne_top,
       ENNReal.sum_ne_top.mpr fun J _=>ENNReal.mul_ne_top ofReal_ne_top (hw.w_lp J).eLpNorm_ne_top⟩
   have hreal:=toReal_mono hfin_rhs hle1
   rw [toReal_add (hw.g_lp L).eLpNorm_ne_top
       (ENNReal.sum_ne_top.mpr fun J _=>ENNReal.mul_ne_top ofReal_ne_top (hw.w_lp J).eLpNorm_ne_top),
     ENNReal.toReal_sum (fun J _=>ENNReal.mul_ne_top ofReal_ne_top (hw.w_lp J).eLpNorm_ne_top)] at hreal
   refine hreal.trans (add_le_add le_rfl ?_)
   rw [mul_sum]
   refine sum_le_sum fun J _=>?_
   have hnn:0 ≤ (∑ p:Fin m,CA p L J)+2*CB L J :=
     add_nonneg (sum_nonneg fun p _=>hCA0 p L J) (mul_nonneg (by norm_num) (hCB0 L J))
   rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hnn]
   refine mul_le_mul_of_nonneg_right ?_ toReal_nonneg
   have hleJ:(∑ p:Fin m,CA p L J)+2*CB L J ≤
       ∑ J':Idx n,((∑ p:Fin m,CA p L J')+2*CB L J') :=
     single_le_sum (fun J' _=>add_nonneg (sum_nonneg fun p _=>hCA0 p L J')
       (mul_nonneg (by norm_num) (hCB0 L J'))) (Finset.mem_univ J)
   exact hleJ.trans (single_le_sum (fun L' _=>sum_nonneg fun J' _ =>
     add_nonneg (sum_nonneg fun p _=>hCA0 p L' J')
       (mul_nonneg (by norm_num) (hCB0 L' J'))) (Finset.mem_univ L))
end BoundaryWeak

section WeakNormal
open Filter
open scoped Topology Manifold
theorem h_127 (e:E n) {ε:ℝ} (v:Tan e) {f:E n → ℂ} (hfm:Measurable f) :
   Measurable (h_100 e ε v f):=by
 have hj:StronglyMeasurable (fun p:E n × Tan e =>
     (fderiv ℝ (moll (Tan e) ε) p.2 v:ℂ)*f (p.1 - p.2.val)) :=
   ((Complex.continuous_ofReal.measurable.comp
     ((((p14 ε).continuous_fderiv (by simp)).clm_apply continuous_const).measurable.comp
       measurable_snd)).mul
     (hfm.comp (measurable_fst.sub ((p90 e).continuous.measurable.comp measurable_snd)))).stronglyMeasurable
 exact hj.integral_prod_right.measurable
theorem h_128 {f:E n → ℂ} (hf:ContDiff ℝ ∞ f) (hcs:HasCompactSupport f) :
   ∃ M:ℝ,0 ≤ M ∧ ∀ y:E n,‖f y‖ ≤ M:=by
 obtain ⟨M,hM⟩:=hcs.isCompact.exists_bound_of_continuousOn hf.continuous.continuousOn
 refine ⟨max M 0,le_max_right _ _,fun y=>?_⟩
 by_cases hy:y ∈ tsupport f
 · exact (hM y hy).trans (le_max_left _ _)
 · rw [zNT hy,norm_zero]; exact le_max_right _ _
def h_129 (e:E n) (ε:ℝ) (m:ℕ) (v:Fin m → Tan e)
   (A:Fin m → Idx n → Idx n → E n → ℂ) (B:Idx n → Idx n → E n → ℂ)
   (w gε:Form n) (L:Idx n) (y:E n):ℂ :=
 -gε L y+(∑ J,B L J y*p91 e ε (w J) y) -
   ∑ p:Fin m,∑ J,(A p L J y*h_100 e ε (v p) (w J) y +
     fderiv ℝ (A p L J) y (v p).val*p91 e ε (w J) y)
theorem h_130 (e:E n) {W₀:Set (E n)} {P:Idx n → Idx n → ℂ}
   {m:ℕ} {v:Fin m → Tan e} {A:Fin m → Idx n → Idx n → E n → ℂ}
   {B:Idx n → Idx n → E n → ℂ}
   (hA:∀ p L J,ContDiff ℝ ∞ (A p L J) ∧ HasCompactSupport (A p L J))
   (hB:∀ L J,ContDiff ℝ ∞ (B L J) ∧ HasCompactSupport (B L J))
   {w gε:Form n} {ε:ℝ} (hε:0 < ε)
   (hw_m:∀ J,Measurable (w J)) (hw_lp:∀ J,MemLp (w J) 2 volume)
   (hwh:WeakHalf e W₀ P m v A B (fun J=>p91 e ε (w J)) gε) (L:Idx n) :
   Measurable (h_129 e ε m v A B w gε L) ∧
     MemLp (h_129 e ε m v A B w gε L) 2 (volume:Measure (E n)) ∧
     ∀ φ:E n → ℂ,ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W₀ →
       (∫ y:E n,(∑ J,P L J*p91 e ε (w J) y)*fderiv ℝ φ y e) =
         -(∫ y:E n,h_129 e ε m v A B w gε L y * φ y):=by
 have hB_bd (J:Idx n):=h_128 (hB L J).1 (hB L J).2
 have hA_bd (p:Fin m) (J:Idx n):=h_128 (hA p L J).1 (hA p L J).2
 have hdA_bd (p:Fin m) (J:Idx n) :=
   h_128 (((hA p L J).1.fderiv_right (by simp)).clm_apply contDiff_const)
     ((hA p L J).2.fderiv_apply ℝ (v p).val)
 have hBw_lp (J:Idx n):MemLp (fun y=>B L J y*p91 e ε (w J) y) 2 volume:=by
   obtain ⟨M,_,hM⟩:=hB_bd J
   exact (hwh.w_lp J).of_le_mul (c:=M)
     ((hB L J).1.continuous.measurable.aestronglyMeasurable.mul (hwh.w_lp J).aestronglyMeasurable)
     (evA fun y=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM y) (nNN _))
 have hAwD_lp (p:Fin m) (J:Idx n) :
     MemLp (fun y=>A p L J y*h_100 e ε (v p) (w J) y) 2 volume:=by
   obtain ⟨M,_,hM⟩:=hA_bd p J
   have hd_lp:=h_101 e hε (v p) (hw_m J) (hw_lp J)
   exact hd_lp.of_le_mul (c:=M)
     ((hA p L J).1.continuous.measurable.aestronglyMeasurable.mul hd_lp.aestronglyMeasurable)
     (evA fun y=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM y) (nNN _))
 have hdAw_lp (p:Fin m) (J:Idx n) :
     MemLp (fun y=>fderiv ℝ (A p L J) y (v p).val*p91 e ε (w J) y) 2 volume:=by
   obtain ⟨M,_,hM⟩:=hdA_bd p J
   have hd_c:Continuous (fun y=>fderiv ℝ (A p L J) y (v p).val) :=
     ((hA p L J).1.continuous_fderiv (by simp)).clm_apply continuous_const
   exact (hwh.w_lp J).of_le_mul (c:=M)
     (hd_c.measurable.aestronglyMeasurable.mul (hwh.w_lp J).aestronglyMeasurable)
     (evA fun y=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM y) (nNN _))
 have hmeas:Measurable (h_129 e ε m v A B w gε L):=by
   refine ((hwh.g_meas L).neg.add (Finset.measurable_sum _ fun J _ =>
     (hB L J).1.continuous.measurable.mul (hwh.w_meas J))).sub
     (Finset.measurable_sum _ fun p _=>Finset.measurable_sum _ fun J _ =>
       ((hA p L J).1.continuous.measurable.mul (h_127 e (v p) (hw_m J))).add
         ((((hA p L J).1.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.mul
           (hwh.w_meas J)))
 have hlp:MemLp (h_129 e ε m v A B w gε L) 2 volume :=
   ((hwh.g_lp L).neg.add (memLp_finsetSum _ fun J _=>hBw_lp J)).sub
     (memLp_finsetSum _ fun p _=>memLp_finsetSum _ fun J _=>(hAwD_lp p J).add (hdAw_lp p J))
 refine ⟨hmeas,hlp,fun φ hφ_cd hφ_cs hφ_sub=>?_⟩
 let ψ:Form n:=fun L'=>if L'=L then φ else 0
 have hψ_cd (L':Idx n):ContDiff ℝ ∞ (ψ L'):=by
   by_cases h:L'=L
   · simp [ψ,h,hφ_cd]
   · simp only [ψ,if_neg h]; exact contDiff_const
 have hψ_cs (L':Idx n):HasCompactSupport (ψ L'):=by
   by_cases h:L'=L <;> simp [ψ,h,hφ_cs,HasCompactSupport.zero]
 have hψ_sub (L':Idx n):tsupport (ψ L') ⊆ W₀:=by
   by_cases h:L'=L
   · simpa [ψ,h] using hφ_sub
   · simp [ψ,h]
 have heq:=hwh.eq ψ hψ_cd hψ_cs hψ_sub
 have hzero_l (L':Idx n) (h:L' ≠ L) :
     (∫ y:E n,((∑ J,P L' J*p91 e ε (w J) y)*fderiv ℝ (ψ L') y e +
       (∑ p:Fin m,∑ J,A p L' J y*p91 e ε (w J) y*fderiv ℝ (ψ L') y (v p).val) +
       ∑ J,B L' J y*p91 e ε (w J) y * ψ L' y))=0:=by
   simp [ψ,h]
 have hzero_r (L':Idx n) (h:L' ≠ L):(∫ y:E n,gε L' y * ψ L' y)=0:=by simp [ψ,h]
 rw [Finset.sum_eq_single L (fun L' _ h=>hzero_l L' h) (by simp),
   Finset.sum_eq_single L (fun L' _ h=>hzero_r L' h) (by simp)] at heq
 simp only [ψ,↓reduceIte] at heq
 have hφ_lp:MemLp φ 2 volume:=hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cs
 have hD_lp (u:E n):MemLp (fun y=>fderiv ℝ φ y u) 2 volume :=
   ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
     (hφ_cs.fderiv_apply ℝ u)
 have hAw_lp (p:Fin m) (J:Idx n):MemLp (fun y=>A p L J y*p91 e ε (w J) y) 2 volume:=by
   obtain ⟨M,_,hM⟩:=hA_bd p J
   exact (hwh.w_lp J).of_le_mul (c:=M)
     ((hA p L J).1.continuous.measurable.aestronglyMeasurable.mul (hwh.w_lp J).aestronglyMeasurable)
     (evA fun y=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM y) (nNN _))
 have hi1:Integrable (fun y=>(∑ J,P L J*p91 e ε (w J) y)*fderiv ℝ φ y e) volume :=
   (memLp_finsetSum _ fun J _=>(hwh.w_lp J).const_mul (P L J)).integrable_mul (hD_lp e)
 have hia (p:Fin m) (J:Idx n) :
     Integrable (fun y=>A p L J y*p91 e ε (w J) y*fderiv ℝ φ y (v p).val) volume :=
   (hAw_lp p J).integrable_mul (hD_lp (v p).val)
 have hi2:Integrable (fun y=>∑ p:Fin m,∑ J,A p L J y*p91 e ε (w J) y*fderiv ℝ φ y (v p).val) volume :=
   iFS _ fun p _=>iFS _ fun J _=>hia p J
 have hib (J:Idx n):Integrable (fun y=>B L J y*p91 e ε (w J) y * φ y) volume :=
   (hBw_lp J).integrable_mul hφ_lp
 have hi3:Integrable (fun y=>∑ J,B L J y*p91 e ε (w J) y * φ y) volume :=
   iFS _ fun J _=>hib J
 have hi12:Integrable (fun y=>(∑ J,P L J*p91 e ε (w J) y)*fderiv ℝ φ y e +
     ∑ p:Fin m,∑ J,A p L J y*p91 e ε (w J) y*fderiv ℝ φ y (v p).val) volume:=hi1.add hi2
 rw [integral_add hi12 hi3,integral_add hi1 hi2] at heq
 have hibp_A (p:Fin m) (J:Idx n) :
     (∫ y:E n,A p L J y*p91 e ε (w J) y*fderiv ℝ φ y (v p).val) =
       -(∫ y:E n,(A p L J y*h_100 e ε (v p) (w J) y +
         fderiv ℝ (A p L J) y (v p).val*p91 e ε (w J) y) * φ y):=by
   have hprod:=h_102 e hε (v p) (hw_m J) (hw_lp J)
     ((hA p L J).1.mul hφ_cd) (HasCompactSupport.mul_left hφ_cs)
   have hder (y:E n):fderiv ℝ (fun z=>A p L J z * φ z) y (v p).val =
       fderiv ℝ (A p L J) y (v p).val * φ y+A p L J y*fderiv ℝ φ y (v p).val:=by
     have h:=((hA p L J).1.differentiable (by simp) y).hasFDerivAt.fun_mul
       (hφ_cd.differentiable (by simp) y).hasFDerivAt
     have h':=congrArg (fun T=>T (v p).val) h.fderiv
     simp only [FunLike.coe_add,Pi.add_apply,FunLike.coe_smul,
       Pi.smul_apply,smul_eq_mul] at h'
     linear_combination h'
   have hrew:(∫ y:E n,p91 e ε (w J) y*fderiv ℝ (fun z=>A p L J z * φ z) y (v p).val) =
       (∫ y:E n,fderiv ℝ (A p L J) y (v p).val*p91 e ε (w J) y * φ y) +
       (∫ y:E n,A p L J y*p91 e ε (w J) y*fderiv ℝ φ y (v p).val):=by
     have hi_l:Integrable (fun y=>fderiv ℝ (A p L J) y (v p).val*p91 e ε (w J) y * φ y) volume :=
       (hdAw_lp p J).integrable_mul hφ_lp
     rw [← integral_add hi_l (hia p J)]
     refine iCA (evA fun y=>by dsimp only; rw [hder y]; ring)
   rw [hrew] at hprod
   have h1:(∫ y:E n,(A p L J y*h_100 e ε (v p) (w J) y +
       fderiv ℝ (A p L J) y (v p).val*p91 e ε (w J) y) * φ y) =
     (∫ y:E n,h_100 e ε (v p) (w J) y*(A p L J y * φ y)) +
     (∫ y:E n,fderiv ℝ (A p L J) y (v p).val*p91 e ε (w J) y * φ y):=by
     have hi_r1:Integrable (fun y=>h_100 e ε (v p) (w J) y*(A p L J y * φ y)) volume:=by
       have h':Integrable (fun y=>A p L J y*h_100 e ε (v p) (w J) y * φ y) volume :=
         (hAwD_lp p J).integrable_mul hφ_lp
       exact h'.congr (evA fun y=>by ring)
     have hi_r2:Integrable (fun y=>fderiv ℝ (A p L J) y (v p).val*p91 e ε (w J) y * φ y) volume :=
       (hdAw_lp p J).integrable_mul hφ_lp
     rw [← integral_add hi_r1 hi_r2]
     refine iCA (evA fun y=>by ring)
   rw [h1]
   linear_combination hprod
 have hA_tot:(∫ y:E n,∑ p:Fin m,∑ J,A p L J y*p91 e ε (w J) y*fderiv ℝ φ y (v p).val) =
     -(∫ y:E n,(∑ p:Fin m,∑ J,(A p L J y*h_100 e ε (v p) (w J) y +
       fderiv ℝ (A p L J) y (v p).val*p91 e ε (w J) y)) * φ y):=by
   have hit (p:Fin m) (J:Idx n) :
       Integrable (fun y=>(A p L J y*h_100 e ε (v p) (w J) y +
         fderiv ℝ (A p L J) y (v p).val*p91 e ε (w J) y) * φ y) volume :=
     ((hAwD_lp p J).add (hdAw_lp p J)).integrable_mul hφ_lp
   rw [integral_finsetSum _ fun p _=>iFS _ fun J _=>hia p J]
   have h1:(∑ p:Fin m,∫ y:E n,∑ J,A p L J y*p91 e ε (w J) y*fderiv ℝ φ y (v p).val) =
       -(∑ p:Fin m,∑ J,∫ y:E n,(A p L J y*h_100 e ε (v p) (w J) y +
         fderiv ℝ (A p L J) y (v p).val*p91 e ε (w J) y) * φ y):=by
     rw [← sum_neg_distrib]
     refine fSC fun p _=>?_
     rw [integral_finsetSum _ fun J _=>hia p J,← sum_neg_distrib]
     exact fSC fun J _=>hibp_A p J
   rw [h1]
   congr 1
   simp_rw [sum_mul]
   rw [integral_finsetSum _ fun p _=>iFS _ fun J _=>hit p J]
   refine fSC fun p _=>(integral_finsetSum _ fun J _=>hit p J).symm
 have hrhs_split:(∫ y:E n,h_129 e ε m v A B w gε L y * φ y) =
     -(∫ y:E n,gε L y * φ y)+(∫ y:E n,∑ J,B L J y*p91 e ε (w J) y * φ y) -
       (∫ y:E n,(∑ p:Fin m,∑ J,(A p L J y*h_100 e ε (v p) (w J) y +
         fderiv ℝ (A p L J) y (v p).val*p91 e ε (w J) y)) * φ y):=by
   have hig:Integrable (fun y => -gε L y * φ y) volume:=(hwh.g_lp L).neg.integrable_mul hφ_lp
   have hiB':Integrable (fun y=>(∑ J,B L J y*p91 e ε (w J) y) * φ y) volume :=
     (memLp_finsetSum _ fun J _=>hBw_lp J).integrable_mul hφ_lp
   have hiA':Integrable (fun y=>(∑ p:Fin m,∑ J,(A p L J y*h_100 e ε (v p) (w J) y +
       fderiv ℝ (A p L J) y (v p).val*p91 e ε (w J) y)) * φ y) volume :=
     (memLp_finsetSum _ fun p _=>memLp_finsetSum _ fun J _=>(hAwD_lp p J).add (hdAw_lp p J)).integrable_mul hφ_lp
   have hfun:(fun y=>h_129 e ε m v A B w gε L y * φ y) =
       fun y=>(-gε L y * φ y+(∑ J,B L J y*p91 e ε (w J) y) * φ y) -
         (∑ p:Fin m,∑ J,(A p L J y*h_100 e ε (v p) (w J) y +
           fderiv ℝ (A p L J) y (v p).val*p91 e ε (w J) y)) * φ y:=by
     funext y; simp only [h_129]; ring
   have higB:Integrable (fun y => -gε L y * φ y+(∑ J,B L J y*p91 e ε (w J) y) * φ y) volume :=
     hig.add hiB'
   rw [hfun,integral_sub higB hiA',integral_add hig hiB']
   have hneg:(∫ y:E n, -gε L y * φ y)=-(∫ y:E n,gε L y * φ y):=by
     rw [← integral_neg]; refine iCA (evA fun y=>by ring)
   have hB_eq:(∫ y:E n,(∑ J,B L J y*p91 e ε (w J) y) * φ y) =
       ∫ y:E n,∑ J,B L J y*p91 e ε (w J) y * φ y:=by
     refine iCA (evA fun y=>by dsimp only; rw [sum_mul])
   rw [hneg,hB_eq]
 rw [hrhs_split]
 rw [hA_tot] at heq
 linear_combination heq
theorem h_131 {K V:Set (E n)} (hK:IsCompact K) (hV:IsOpen V) (hsub:K ⊆ V) :
   ∃ η:E n → ℝ,ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
     (∀ y,0 ≤ η y ∧ η y ≤ 1) ∧ (∀ y ∈ K,η y=1) ∧ tsupport η ⊆ V:=by
 obtain ⟨δ,hδ,hthick⟩:=hK.exists_thickening_subset_open hV hsub
 let K':Set (E n):=cthickening (δ / 2) K
 have hK'_comp:IsCompact K':=hK.cthickening
 have hK'_sub:K' ⊆ V :=
   (cthickening_subset_thickening' hδ (by linarith) K).trans hthick
 have hdisj:Disjoint (thickening (δ / 2) K)ᶜ K:=by
   rw [Set.disjoint_compl_left_iff_subset]
   exact Metric.self_subset_thickening (by linarith) K
 obtain ⟨χ,h0,h1,hχ⟩:=exists_contMDiffMap_zero_one_nhds_of_isClosed
   𝓘(ℝ,E n) (n := ⊤) isOpen_thickening.isClosed_compl hK.isClosed hdisj
 have hcd:ContDiff ℝ ∞ (⇑χ:E n → ℝ):=contMDiff_iff_contDiff.mp χ.contMDiff
 have hts:tsupport (⇑χ:E n → ℝ) ⊆ K':=by
   refine closure_minimal ?_ hK'_comp.isClosed
   intro y hy
   by_contra hnot
   apply hy
   have hnot':y ∈ (thickening (δ / 2) K)ᶜ:=fun hm =>
     hnot (Metric.thickening_subset_cthickening _ _ hm)
   exact h0.self_of_nhdsSet y hnot'
 exact ⟨⇑χ,hcd,hK'_comp.of_isClosed_subset (icT _) hts,
   hχ,fun y hy=>h1.self_of_nhdsSet y hy,hts.trans hK'_sub⟩
end WeakNormal

section ChartHelpers
open Filter
open scoped Topology Classical
def h_132 (η:E n → ℝ) (φ:OpenPartialHomeomorph (E n) (E n)) (f:E n → ℂ) (y:E n):ℂ :=
 if y ∈ φ.target then (η y:ℂ)*f (φ.symm y) else 0
theorem h_133 {η:E n → ℝ} {φ:OpenPartialHomeomorph (E n) (E n)} {f:E n → ℂ}
   (hη:ContDiff ℝ ∞ η) (hηsub:tsupport η ⊆ φ.target)
   (hφs:ContDiffOn ℝ ∞ φ.symm φ.target) (hf:ContDiffOn ℝ ∞ f φ.source) :
   ContDiff ℝ ∞ (h_132 η φ f):=by
 rw [contDiff_iff_contDiffAt]
 intro y
 by_cases hy:y ∈ φ.target
 · have hev:h_132 η φ f =ᶠ[𝓝 y] fun z=>(η z:ℂ)*f (φ.symm z):=by
     filter_upwards [φ.open_target.mem_nhds hy] with z hz
     simp [h_132,hz]
   have hf1:ContDiffAt ℝ ∞ (fun z=>(η z:ℂ)) y :=
     (Complex.ofRealCLM.contDiff.comp hη).contDiffAt
   have hf2:ContDiffAt ℝ ∞ (fun z=>f (φ.symm z)) y :=
     (hf.contDiffAt (φ.open_source.mem_nhds (φ.map_target hy))).comp y
       (hφs.contDiffAt (φ.open_target.mem_nhds hy))
   exact (hf1.mul hf2).congr_of_eventuallyEq hev
 · have hnot:y ∉ tsupport η:=fun hm=>hy (hηsub hm)
   have hev:h_132 η φ f =ᶠ[𝓝 y] 0:=by
     filter_upwards [(icT η).isOpen_compl.mem_nhds hnot] with z hz
     have h0:η z=0:=zNT hz
     simp [h_132,h0]
   exact contDiffAt_const.congr_of_eventuallyEq hev
theorem h_134 (η:E n → ℝ) (φ:OpenPartialHomeomorph (E n) (E n)) (f:E n → ℂ) :
   tsupport (h_132 η φ f) ⊆ tsupport η :=
 closure_minimal (fun y hy=>by
   by_contra hnot
   apply hy
   simp [h_132,zNT hnot]) (icT η)
theorem h_135 {η:E n → ℝ} (hηcs:HasCompactSupport η)
   (φ:OpenPartialHomeomorph (E n) (E n)) (f:E n → ℂ) :
   HasCompactSupport (h_132 η φ f) :=
 hηcs.isCompact.of_isClosed_subset (icT _) (h_134 η φ f)
def h_136 (φ:OpenPartialHomeomorph (E n) (E n)) (g:E n → ℂ) (x:E n):ℂ :=
 if x ∈ φ.source then g (φ x) else 0
theorem h_137 {φ:OpenPartialHomeomorph (E n) (E n)} {g:E n → ℂ}
   (hφ:ContDiffOn ℝ ∞ φ φ.source) (hg:ContDiff ℝ ∞ g)
   (hgcs:HasCompactSupport g) (hgs:tsupport g ⊆ φ.target) :
   ContDiff ℝ ∞ (h_136 φ g):=by
 have hcomp:IsCompact (φ.symm '' tsupport g) :=
   hgcs.isCompact.image_of_continuousOn (φ.continuousOn_symm.mono hgs)
 rw [contDiff_iff_contDiffAt]
 intro x
 by_cases hx:x ∈ φ.source
 · have hev:h_136 φ g =ᶠ[𝓝 x] fun z=>g (φ z):=by
     filter_upwards [φ.open_source.mem_nhds hx] with z hz
     simp [h_136,hz]
   exact (hg.contDiffAt.comp x (hφ.contDiffAt (φ.open_source.mem_nhds hx))).congr_of_eventuallyEq hev
 · have hnot:x ∉ φ.symm '' tsupport g:=by
     rintro ⟨y,hy,rfl⟩; exact hx (φ.map_target (hgs hy))
   have hev:h_136 φ g =ᶠ[𝓝 x] 0:=by
     filter_upwards [hcomp.isClosed.isOpen_compl.mem_nhds hnot] with z hz
     by_cases hzs:z ∈ φ.source
     · have hfz:φ z ∉ tsupport g:=fun hm=>hz ⟨φ z,hm,φ.left_inv hzs⟩
       simp [h_136,hzs,zNT hfz]
     · simp [h_136,hzs]
   exact contDiffAt_const.congr_of_eventuallyEq hev
theorem h_138 {φ:OpenPartialHomeomorph (E n) (E n)} {g:E n → ℂ}
   (hgcs:HasCompactSupport g) (hgs:tsupport g ⊆ φ.target) :
   tsupport (h_136 φ g) ⊆ φ.symm '' tsupport g:=by
 have hcomp:IsCompact (φ.symm '' tsupport g) :=
   hgcs.isCompact.image_of_continuousOn (φ.continuousOn_symm.mono hgs)
 refine closure_minimal ?_ hcomp.isClosed
 intro x hx
 by_contra hnot
 apply hx
 by_cases hxs:x ∈ φ.source
 · have hfx:φ x ∉ tsupport g:=fun hm=>hnot ⟨φ x,hm,φ.left_inv hxs⟩
   simp [h_136,hxs,zNT hfx]
 · simp [h_136,hxs]
theorem h_139 {φ:OpenPartialHomeomorph (E n) (E n)} {g:E n → ℂ}
   (hgcs:HasCompactSupport g) (hgs:tsupport g ⊆ φ.target) :
   HasCompactSupport (h_136 φ g) :=
 (hgcs.isCompact.image_of_continuousOn (φ.continuousOn_symm.mono hgs)).of_isClosed_subset
   (icT _) (h_138 hgcs hgs)
theorem h_140 {r:E n → ℝ} (hr:ContDiff ℝ ∞ r) {e:E n} (he:‖e‖ = 1)
   {φ:OpenPartialHomeomorph (E n) (E n)}
   (hφ_eq:∀ x ∈ φ.source,φ x=p80 r e x)
   (hpos:∀ x ∈ φ.source,0 < fderiv ℝ r x e)
   {s:Set (E n)} (hs_sub:s ⊆ φ.source) (hs_m:MeasurableSet s) (F:E n → ℂ) :
   (∫ y in φ '' s,F y)=∫ x in s,(fderiv ℝ r x e:ℂ)*F (φ x):=by
 have hder:∀ x ∈ s,HasFDerivWithinAt φ (fderiv ℝ (p80 r e) x) s x:=fun x hx=>by
   have heq:φ =ᶠ[𝓝 x] p80 r e:=by
     filter_upwards [φ.open_source.mem_nhds (hs_sub hx)] with z hz
     exact hφ_eq z hz
   have hfd:HasFDerivAt φ (fderiv ℝ (p80 r e) x) x :=
     (p83 hr e x).congr_of_eventuallyEq heq |>.congr_fderiv
       (p83 hr e x).fderiv.symm
   exact hfd.hasFDerivWithinAt
 have h:=MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hs_m hder
   (φ.injOn.mono hs_sub) F
 rw [h]
 refine sICF hs_m fun x hx=>?_
 rw [h_117 hr he x,abs_of_pos (hpos x (hs_sub hx)),Complex.real_smul]
def h_141 (v:E n) (I J:Idx n):ℂ:=p58 v (Pi.single J 1) I
theorem h_142 (v:E n) (a:Idx n → ℂ) (I:Idx n) :
   p58 v a I=∑ J:Idx n,h_141 v I J*a J:=by
 have hext (w:E n) (b:Idx n → ℂ) (K:Idx n) :
     p52 w b K=∑ J:Idx n,p52 w (Pi.single J 1) K*b J:=by
   simp only [p52,sum_mul]
   rw [sum_comm]
   refine fSC fun j _=>?_
   unfold p48
   split
   · rename_i hj
     rw [Finset.sum_eq_single (K.erase j)]
     · simp; ring
     · intro J _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
     · simp
   · simp
 have hint (w:E n) (b:Idx n → ℂ) (K:Idx n) :
     p53 w b K=∑ J:Idx n,p53 w (Pi.single J 1) K*b J:=by
   simp only [p53,sum_mul]
   rw [sum_comm]
   refine fSC fun j _=>?_
   unfold p49
   split
   · simp
   · rename_i hj
     rw [Finset.sum_eq_single (insert j K)]
     · simp; ring
     · intro J _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
     · simp
 simp only [p58,h_141,sub_mul,sum_sub_distrib]
 congr 1
 · rw [Finset.sum_eq_single I]
   · simp only [Pi.single_eq_same,one_mul]
   · intro J _ hne; simp only [Pi.single_eq_of_ne (Ne.symm hne),zero_mul]
   · simp
 · calc 2*p52 v (p53 v a) I
       = 2 * ∑ K,p52 v (Pi.single K 1) I*(∑ J,p53 v (Pi.single J 1) K*a J):=by
           rw [hext]; congr 1; refine fSC fun K _=>by rw [hint]
     _ = ∑ J,(2 * ∑ K,p52 v (Pi.single K 1) I*p53 v (Pi.single J 1) K)*a J:=by
           simp_rw [mul_sum]
           rw [sum_comm]
           refine fSC fun J _=>?_
           rw [sum_mul]
           refine fSC fun K _=>by ring
     _ = ∑ J,2*p52 v (p53 v (Pi.single J 1)) I*a J:=by
           refine fSC fun J _=>by rw [hext]
theorem h_143 {ι:Type} (I:Finset ι) {f:ι → E n → ℂ} {S:Set (E n)}
   (hS:IsClosed S) (hf:∀ i ∈ I,tsupport (f i) ⊆ S) :
   tsupport (fun x=>∑ i ∈ I,f i x) ⊆ S :=
 closure_minimal (fun x hx=>by
   by_contra hnot
   apply hx
   refine sum_eq_zero fun i hi=>zNT fun hm=>hnot (hf i hi hm)) hS
theorem h_144 {f:E n → ℂ}:tsupport (star f) ⊆ tsupport f :=
 closure_minimal (fun _ hx=>subset_closure fun h=>hx (by simp [h])) (icT f)
theorem h_145 {c:ℂ} {f:E n → ℂ}:tsupport (c • f) ⊆ tsupport f :=
 closure_minimal (fun _ hx=>subset_closure fun h=>hx (by simp [h])) (icT f)
theorem h_146 {ι:Type} (I:Finset ι) {f:ι → E n → ℂ}
   (hf:∀ i ∈ I,HasCompactSupport (f i)) :
   HasCompactSupport (fun x=>∑ i ∈ I,f i x):=by
 have hcomp:IsCompact (⋃ i ∈ I,tsupport (f i)) :=
   I.isCompact_biUnion fun i hi=>(hf i hi).isCompact
 exact hcomp.of_isClosed_subset (icT _)
   (h_143 I hcomp.isClosed fun i hi=>Set.subset_iUnion₂_of_subset i hi subset_rfl)
theorem h_147 {v:E n → E n} {U:Set (E n)} (hv:ContDiffOn ℝ ∞ v U) (I J:Idx n) :
   ContDiffOn ℝ ∞ (fun x=>h_141 (v x) I J) U:=by
 have hcoord (j:Fin n):ContDiffOn ℝ ∞ (fun x=>v x j) U :=
   ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin n=>ℂ) j).contDiff).comp_contDiffOn hv
 have hconj (j:Fin n):ContDiffOn ℝ ∞ (fun x=>conj (v x j)) U :=
   Complex.conjCLE.contDiff.comp_contDiffOn (hcoord j)
 have hint (K:Idx n):ContDiffOn ℝ ∞ (fun x=>p53 (v x) (Pi.single J 1) K) U :=
   ContDiffOn.sum fun j _=>(hconj j).mul contDiffOn_const
 have hext:ContDiffOn ℝ ∞ (fun x=>p52 (v x) (fun K=>p53 (v x) (Pi.single J 1) K) I) U :=
   ContDiffOn.sum fun j _=>by
     refine (hcoord j).mul ?_
     unfold p48
     split
     · exact contDiffOn_const.mul (hint _)
     · exact contDiffOn_const
 exact contDiffOn_const.sub (contDiffOn_const.mul hext)
def h_148 {e:E n} (he:‖e‖ = 1) (p:Fin (n+n)):Tan e :=
 Sum.elim (fun j=>⟨p74 e (EuclideanSpace.single j 1),p77 he _⟩)
   (fun j=>⟨p74 e (EuclideanSpace.single j Complex.I),p77 he _⟩)
   (finSumFinEquiv.symm p)
theorem h_149 (f:Fin (n+n) → ℂ) :
   (∑ p:Fin (n+n),f p) =
     (∑ j:Fin n,f (finSumFinEquiv (Sum.inl j))) +
     (∑ j:Fin n,f (finSumFinEquiv (Sum.inr j))):=by
 rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _=>rfl),Fintype.sum_sum_type]
theorem h_150 {W:Set (E n)} (hW:IsOpen W)
   {f:E n → ℂ} (hf:ContinuousOn f W)
   (h0:∀ φ:E n → ℂ,ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
     (∫ y:E n,f y * φ y)=0) :
   ∀ y ∈ W,f y=0:=by
 intro y₀ hy₀
 by_contra hne
 have hpos:0 < ‖f y₀‖ := norm_pos_iff.mpr hne
 obtain ⟨r₁,hr₁,hball₁⟩:=Metric.isOpen_iff.mp hW y₀ hy₀
 have hcontAt:ContinuousAt f y₀:=hf.continuousAt (hW.mem_nhds hy₀)
 obtain ⟨r₂,hr₂,hball₂⟩:=Metric.continuousAt_iff.mp hcontAt (‖f y₀‖ / 2) (by linarith)
 let ε:ℝ:=min (r₁ / 2) (r₂ / 2)
 have hε:0 < ε:=lt_min (by linarith) (by linarith)
 let φ:E n → ℂ:=fun y=>(moll (E n) ε (y - y₀):ℂ)*conj (f y₀)
 have hφ_cd:ContDiff ℝ ∞ φ :=
   (Complex.ofRealCLM.contDiff.comp ((p14 ε).comp (contDiff_id.sub contDiff_const))).mul
     contDiff_const
 have hφ_sub:tsupport φ ⊆ closedBall y₀ ε:=by
   refine closure_minimal ?_ Metric.isClosed_closedBall
   intro y hy
   have h1':y - y₀ ∈ tsupport (moll (E n) ε) :=
     subset_closure fun (hm:moll (E n) ε (y - y₀)=0)=>hy (by simp [φ,hm])
   have h1:=p17 hε h1'
   rwa [mem_closedBall,dist_zero_right,← dist_eq_norm] at h1
 have hφ_W:tsupport φ ⊆ W :=
   hφ_sub.trans fun y hy=>hball₁ (lt_of_le_of_lt (mem_closedBall.mp hy)
     (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
 have hφ_cs:HasCompactSupport φ :=
   (isCompact_closedBall y₀ ε).of_isClosed_subset (icT _) hφ_sub
 have hint0:=h0 φ hφ_cd hφ_cs hφ_W
 have hre0:(∫ y:E n,(f y * φ y).re)=0:=by
   have hi:Integrable (fun y=>f y * φ y) volume:=by
     have hsub2:tsupport (fun y=>f y * φ y) ⊆ closedBall y₀ ε :=
       tsupport_mul_subset_right.trans hφ_sub
     have hcs2:HasCompactSupport (fun y=>f y * φ y) :=
       (isCompact_closedBall y₀ ε).of_isClosed_subset (icT _) hsub2
     have hco:Continuous (fun y=>f y * φ y):=by
       rw [continuous_iff_continuousAt]
       intro y
       by_cases hy:y ∈ W
       · exact (hf.continuousAt (hW.mem_nhds hy)).mul hφ_cd.continuous.continuousAt
       · have hnot:y ∉ tsupport φ:=fun hm=>hy (hφ_W hm)
         exact (continuousAt_const (y:=(0:ℂ))).congr (by
           filter_upwards [(icT φ).isOpen_compl.mem_nhds hnot] with z hz
           simp [zNT hz])
     exact hco.integrable_of_hasCompactSupport hcs2
   change ∫ y:E n,RCLike.re (f y * φ y)=0
   rw [integral_re hi,hint0,map_zero]
 have hge:∀ y:E n,(‖f y₀‖ ^ 2 / 2)*moll (E n) ε (y - y₀) ≤ (f y * φ y).re:=by
   intro y
   by_cases hy:y ∈ closedBall y₀ ε
   · have hd:dist y y₀ < r₂ :=
       lt_of_le_of_lt (mem_closedBall.mp hy) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
     have hdiff:‖f y - f y₀‖ < ‖f y₀‖ / 2:=by rw [← dist_eq_norm]; exact hball₂ hd
     have hm0:0 ≤ moll (E n) ε (y - y₀):=p15 hε _
     have hrew:(f y * φ y).re=moll (E n) ε (y - y₀)*(f y*conj (f y₀)).re:=by
       simp only [φ,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
         Complex.conj_re,Complex.conj_im]
       ring
     have hre_ge:‖f y₀‖ ^ 2 / 2 ≤ (f y*conj (f y₀)).re:=by
       have h1:(f y*conj (f y₀)).re=‖f y₀‖ ^ 2+((f y - f y₀)*conj (f y₀)).re:=by
         have hs:f y*conj (f y₀)=f y₀ * conj (f y₀)+(f y - f y₀)*conj (f y₀):=by ring
         rw [hs,Complex.add_re,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
       have h2 : |((f y - f y₀)*conj (f y₀)).re| ≤ ‖f y₀‖ ^ 2 / 2:=by
         calc |((f y - f y₀)*conj (f y₀)).re| ≤ ‖(f y - f y₀)*conj (f y₀)‖ := Complex.abs_re_le_norm _
           _ = ‖f y - f y₀‖ * ‖f y₀‖ := by rw [norm_mul,RCLike.norm_conj]
           _ ≤ (‖f y₀‖ / 2)*‖f y₀‖ := mul_le_mul_of_nonneg_right hdiff.le (nNN _)
           _ = ‖f y₀‖ ^ 2 / 2:=by ring
       linarith [neg_abs_le ((f y - f y₀)*conj (f y₀)).re]
     rw [hrew,mul_comm (‖f y₀‖ ^ 2 / 2)]
     exact mul_le_mul_of_nonneg_left hre_ge hm0
   · have h0':moll (E n) ε (y - y₀)=0 :=
       zNT fun hm=>hy (by
         have h1:=p17 hε hm
         rwa [mem_closedBall,dist_zero_right,← dist_eq_norm] at h1)
     simp [φ,h0']
 have hlhs_int:Integrable (fun y:E n=>(‖f y₀‖ ^ 2 / 2)*moll (E n) ε (y - y₀)) volume :=
   ((p19 hε).comp_sub_right y₀).const_mul _
 have hrhs_int:Integrable (fun y:E n=>(f y * φ y).re) volume:=by
   have hco:Continuous (fun y=>(f y * φ y).re):=by
     refine Complex.continuous_re.comp ?_
     rw [continuous_iff_continuousAt]
     intro y
     by_cases hy:y ∈ W
     · exact (hf.continuousAt (hW.mem_nhds hy)).mul hφ_cd.continuous.continuousAt
     · have hnot:y ∉ tsupport φ:=fun hm=>hy (hφ_W hm)
       exact (continuousAt_const (y:=(0:ℂ))).congr (by
         filter_upwards [(icT φ).isOpen_compl.mem_nhds hnot] with z hz
         simp [zNT hz])
   exact hco.integrable_of_hasCompactSupport
     ((isCompact_closedBall y₀ ε).of_isClosed_subset (icT _)
       ((tsupport_comp_subset (by simp) _).trans (tsupport_mul_subset_right.trans hφ_sub)))
 have hle:=integral_mono hlhs_int hrhs_int hge
 rw [integral_const_mul,integral_sub_right_eq_self (moll (E n) ε) y₀,p20 hε,mul_one,hre0] at hle
 have:0 < ‖f y₀‖ ^ 2 / 2:=by positivity
 linarith
end ChartHelpers

section ChartDataSec
open Filter
open scoped Topology Classical
structure ChartData (Ω:Set (E n)) (r:E n → ℝ) where
 k:Fin n
 e:E n
 he:‖e‖ = 1
 φ:OpenPartialHomeomorph (E n) (E n)
 v:E n → E n
 β:E n → ℂ
 hφ_eq:∀ x ∈ φ.source,φ x=p80 r e x
 hφ_cd:ContDiffOn ℝ ∞ φ φ.source
 hφs_cd:ContDiffOn ℝ ∞ φ.symm φ.target
 hv_cd:ContDiffOn ℝ ∞ v φ.source
 hβ_cd:ContDiffOn ℝ ∞ β φ.source
 hgood:∀ x ∈ φ.source,‖v x‖ = 1 ∧ β x ≠ 0 ∧ 0 < fderiv ℝ r x e
 hext:∀ x ∈ φ.source,∀ a,p52 (p69 r x) (p58 (v x) a) =
   fun L=>β x*p58 (v x) (p52 (EuclideanSpace.single k 1) a) L
 hint:∀ x ∈ φ.source,∀ a,p53 (p69 r x) (p58 (v x) a) =
   fun K=>conj (β x)*p58 (v x) (p53 (EuclideanSpace.single k 1) a) K
 hΩ_src:∀ x ∈ φ.source,x ∈ Ω ↔ ⟪e,φ x⟫_ℝ < 0
 hΩ_tgt:∀ y ∈ φ.target,φ.symm y ∈ Ω ↔ ⟪e,y⟫_ℝ < 0
theorem h_151 {r:E n → ℝ} (hr:Definer Ω r) {x₀:E n} (hx₀:x₀ ∈ frontier Ω) :
   ∃ c:ChartData Ω r,x₀ ∈ c.φ.source:=by
 obtain ⟨k,e,U₀,v,β,he,_,hU₀,hx₀U,hv,hβ,hgood,hext,hint⟩:=p73 hr hx₀
 obtain ⟨φ,hxφ,hsub,hφ_eq,hφ_cd,hφs_cd,hΩ_src,hΩ_tgt⟩ :=
   p86 hr he hU₀ hx₀U (fun x hx=>(hgood x hx).2.2)
 exact ⟨⟨k,e,he,φ,v,β,hφ_eq,hφ_cd,hφs_cd,hv.mono hsub,hβ.mono hsub,
   fun x hx=>hgood x (hsub hx),fun x hx=>hext x (hsub hx),
   fun x hx=>hint x (hsub hx),hΩ_src,hΩ_tgt⟩,hxφ⟩
theorem h_152 {r:E n → ℝ} (hr:ContDiff ℝ ∞ r) (c:ChartData Ω r)
   {s:Set (E n)} (hs_sub:s ⊆ c.φ.source) (hs_m:MeasurableSet s) (F:E n → ENNReal) :
   (∫⁻ y in c.φ '' s,F y) =
     ∫⁻ x in s,ofReal (fderiv ℝ r x c.e)*F (c.φ x):=by
 have hder:∀ x ∈ s,HasFDerivWithinAt c.φ (fderiv ℝ (p80 r c.e) x) s x:=fun x hx=>by
   have heq:c.φ =ᶠ[𝓝 x] p80 r c.e:=by
     filter_upwards [c.φ.open_source.mem_nhds (hs_sub hx)] with z hz
     exact c.hφ_eq z hz
   have hfd:HasFDerivAt c.φ (fderiv ℝ (p80 r c.e) x) x :=
     (p83 hr c.e x).congr_of_eventuallyEq heq |>.congr_fderiv
       (p83 hr c.e x).fderiv.symm
   exact hfd.hasFDerivWithinAt
 have h:=MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
   (μ:=(volume:Measure (E n))) hs_m hder (c.φ.injOn.mono hs_sub) F
 rw [h]
 refine setLIntegral_congr_fun hs_m fun x hx=>?_
 rw [h_117 hr c.he x,abs_of_pos (c.hgood x (hs_sub hx)).2.2]
theorem image_source_inter_Ω (c:ChartData Ω r) :
   c.φ '' (c.φ.source ∩ Ω)=c.φ.target ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}:=by
 ext y; constructor
 · rintro ⟨x,⟨hx1,hx2⟩,rfl⟩
   exact ⟨c.φ.map_source hx1,(c.hΩ_src x hx1).mp hx2⟩
 · rintro ⟨hy1,hy2⟩
   refine ⟨c.φ.symm y,⟨c.φ.map_target hy1,(c.hΩ_tgt y hy1).mpr hy2⟩,c.φ.right_inv hy1⟩
theorem h_154 {Y:Type} [TopologicalSpace Y] [MeasurableSpace Y]
   [BorelSpace Y] [Zero Y] {s:Set (E n)} (hs:IsOpen s) {f:E n → Y} (hf:ContinuousOn f s) :
   Measurable (fun y:E n=>if y ∈ s then f y else 0):=by
 refine measurable_of_isOpen fun U hU=>?_
 have hpre:(fun y:E n=>if y ∈ s then f y else 0) ⁻¹' U =
     (s ∩ f ⁻¹' U) ∪ (if (0:Y) ∈ U then sᶜ else ∅):=by
   ext y; by_cases hy:y ∈ s <;> by_cases h0:(0:Y) ∈ U <;> simp [hy,h0]
 rw [hpre]
 refine (hf.isOpen_inter_preimage hs hU).measurableSet.union ?_
 split
 · exact hs.measurableSet.compl
 · exact MeasurableSet.empty
theorem h_155 (c:ChartData Ω r) {f:E n → ℂ} (hf:ContinuousOn f c.φ.source)
   {u:E n → ℂ} (hu:Measurable u) :
   Measurable (fun y:E n =>
     if y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 then f (c.φ.symm y)*u (c.φ.symm y) else 0):=by
 have hs:MeasurableSet (c.φ.target ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}) :=
   c.φ.open_target.measurableSet.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet
 have hsymm_m:Measurable (fun y:E n=>if y ∈ c.φ.target then c.φ.symm y else 0) :=
   h_154 c.φ.open_target c.φ.continuousOn_symm
 have hf_m:Measurable (fun y:E n=>if y ∈ c.φ.target then f (c.φ.symm y) else 0) :=
   h_154 c.φ.open_target (hf.comp c.φ.continuousOn_symm c.φ.mapsTo_symm)
 have hu_m:Measurable (fun y:E n=>u (if y ∈ c.φ.target then c.φ.symm y else 0)) :=
   hu.comp hsymm_m
 have heq:(fun y:E n =>
     if y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 then f (c.φ.symm y)*u (c.φ.symm y) else 0) =
     (c.φ.target ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}).indicator
       (fun y=>(if y ∈ c.φ.target then f (c.φ.symm y) else 0) *
         u (if y ∈ c.φ.target then c.φ.symm y else 0)):=by
   funext y
   by_cases h1:y ∈ c.φ.target <;> by_cases h2:⟪c.e,y⟫_ℝ < 0 <;> simp [h1,h2]
 rw [heq]
 exact (hf_m.mul hu_m).indicator hs
theorem h_156 {r:E n → ℝ} (hr:Definer Ω r) (c:ChartData Ω r)
   {K₀:Set (E n)} (hK₀:IsCompact K₀) (hK₀_sub:K₀ ⊆ c.φ.source)
   {f:E n → ℂ} (hf:ContinuousOn f c.φ.source)
   {u:E n → ℂ} (hu_m:Measurable u) (hu_lp:MemLp u 2 (volume:Measure (E n)))
   (hu_supp:∀ᵐ x:E n,x ∉ K₀ → u x=0) :
   MemLp (fun y:E n =>
     if y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 then f (c.φ.symm y)*u (c.φ.symm y) else 0)
     2 (volume:Measure (E n)) ∧
   ∀ᵐ y:E n,y ∉ c.φ '' K₀ →
     (if y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 then f (c.φ.symm y)*u (c.φ.symm y) else 0)=0:=by
 let g:E n → ℂ:=fun y =>
   if y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 then f (c.φ.symm y)*u (c.φ.symm y) else 0
 have hgm:Measurable g:=h_155 c hf hu_m
 have hcont_w:ContinuousOn (fun x=>fderiv ℝ r x c.e*‖f x‖ ^ 2) K₀ :=
   (((hr.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.mul
     ((hf.mono hK₀_sub).norm.pow 2))
 obtain ⟨M,hM⟩:=hK₀.exists_bound_of_continuousOn hcont_w
 let M':ℝ:=max M 0
 have hM0:0 ≤ M':=le_max_right _ _
 have hs_m:MeasurableSet (c.φ.source ∩ Ω):=c.φ.open_source.measurableSet.inter hr.openSet.measurableSet
 have ht_m:MeasurableSet (c.φ.target ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}) :=
   c.φ.open_target.measurableSet.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet
 have hlt:∫⁻ y:E n,‖g y‖ₑ ^ (2:ℝ) < ⊤ := by
   have h1:(∫⁻ y:E n,‖g y‖ₑ ^ (2:ℝ)) =
       ∫⁻ y in c.φ '' (c.φ.source ∩ Ω),‖f (c.φ.symm y)*u (c.φ.symm y)‖ₑ ^ (2:ℝ):=by
     rw [image_source_inter_Ω c,← lintegral_indicator ht_m]
     refine lintegral_congr fun y=>?_
     by_cases hy:y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0
     · simp [g,hy]
     · simp [g,hy]
   rw [h1,h_152 hr.smooth c inter_subset_left hs_m]
   have hle:(∫⁻ x in c.φ.source ∩ Ω,ofReal (fderiv ℝ r x c.e) *
       ‖f (c.φ.symm (c.φ x))*u (c.φ.symm (c.φ x))‖ₑ ^ (2:ℝ)) ≤
       ∫⁻ x:E n,ofReal M'*‖u x‖ₑ ^ (2:ℝ):=by
     have hle1:(∫⁻ x in c.φ.source ∩ Ω,ofReal (fderiv ℝ r x c.e) *
         ‖f (c.φ.symm (c.φ x))*u (c.φ.symm (c.φ x))‖ₑ ^ (2:ℝ)) ≤
         ∫⁻ x in c.φ.source ∩ Ω,ofReal M'*‖u x‖ₑ ^ (2:ℝ):=by
       refine lintegral_mono_ae ?_
       filter_upwards [ae_restrict_of_ae hu_supp,ae_restrict_mem hs_m] with x hx hxmem
       have hxs:x ∈ c.φ.source:=hxmem.1
       rw [c.φ.left_inv hxs]
       by_cases hxK:x ∈ K₀
       · rw [enorm_mul,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← mul_assoc]
         refine mul_le_mul_of_nonneg_right ?_ bot_le
         have hbd:fderiv ℝ r x c.e*‖f x‖ ^ 2 ≤ M':=by
           have:=hM x hxK
           rw [Real.norm_of_nonneg (mul_nonneg (c.hgood x hxs).2.2.le (sq_nonneg _))] at this
           exact this.trans (le_max_left _ _)
         rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (nNN _) (by norm_num),
           ← ofReal_mul (c.hgood x hxs).2.2.le]
         exact ENNReal.ofReal_le_ofReal (by simpa [Real.rpow_two] using hbd)
       · rw [hx hxK]; simp
     exact hle1.trans ((lintegral_mono_set (subset_univ _)).trans_eq (by simp))
   refine lt_of_le_of_lt hle ?_
   rw [lintegral_const_mul _ (hu_m.enorm.pow_const _)]
   have hu_fin:∫⁻ x:E n,‖u x‖ₑ ^ (2:ℝ) < ⊤ := by
     have hne:=hu_lp.eLpNorm_lt_top
     rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hne
     simp only [ENNReal.toReal_ofNat] at hne
     exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num:(0:ℝ) < 1 / 2)).mp hne
   exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_fin
 have hlp:MemLp g 2 volume:=by
   refine ⟨hgm.aestronglyMeasurable,?_⟩
   rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat]
   exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
 have hsupp:∀ᵐ y:E n,y ∉ c.φ '' K₀ → g y=0:=by
   have hK₁_m:MeasurableSet (c.φ '' K₀)ᶜ :=
     (hK₀.image_of_continuousOn (c.φ.continuousOn_toFun.mono hK₀_sub)).isClosed.measurableSet.compl
   have h0:∫⁻ y in (c.φ '' K₀)ᶜ,‖g y‖ₑ = 0:=by
     have hsub:(c.φ '' K₀)ᶜ ∩ (c.φ.target ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}) =
         c.φ '' ((c.φ.source ∩ Ω) \ K₀):=by
       ext y; constructor
       · rintro ⟨hyK,hy1,hy2⟩
         refine ⟨c.φ.symm y,⟨⟨c.φ.map_target hy1,(c.hΩ_tgt y hy1).mpr hy2⟩,fun hm=>hyK ⟨c.φ.symm y,hm,c.φ.right_inv hy1⟩⟩,c.φ.right_inv hy1⟩
       · rintro ⟨x,⟨⟨hx1,hx2⟩,hxK⟩,rfl⟩
         refine ⟨fun ⟨x',hx'K,heq⟩=>hxK ((c.φ.injOn (hK₀_sub hx'K) hx1 heq) ▸ hx'K),
           c.φ.map_source hx1,(c.hΩ_src x hx1).mp hx2⟩
     have h1:(∫⁻ y in (c.φ '' K₀)ᶜ,‖g y‖ₑ) =
         ∫⁻ y in c.φ '' ((c.φ.source ∩ Ω) \ K₀),‖g y‖ₑ:=by
       rw [← hsub,inter_comm,← Measure.restrict_restrict ht_m,← lintegral_indicator ht_m]
       refine setLIntegral_congr_fun hK₁_m fun y _=>?_
       by_cases hy:y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 <;> simp [g,hy]
     rw [h1,h_152 hr.smooth c (sdiff_subset.trans inter_subset_left) (hs_m.diff hK₀.isClosed.measurableSet)]
     have heq_f:∀ᵐ x ∂volume.restrict ((c.φ.source ∩ Ω) \ K₀),
         ofReal (fderiv ℝ r x c.e)*‖g (c.φ x)‖ₑ = 0:=by
       filter_upwards [ae_restrict_of_ae hu_supp,ae_restrict_mem (hs_m.diff hK₀.isClosed.measurableSet)] with x hx ⟨⟨hx1,hx2⟩,hxK⟩
       simp [g,c.φ.map_source hx1,(c.hΩ_src x hx1).mp hx2,c.φ.left_inv hx1,hx hxK]
     exact (lintegral_congr_ae heq_f).trans (by simp)
   have hae:∀ᵐ y ∂volume.restrict (c.φ '' K₀)ᶜ,‖g y‖ₑ = 0 :=
     (lintegral_eq_zero_iff hgm.enorm).mp h0
   rw [ae_restrict_iff' hK₁_m] at hae
   filter_upwards [hae] with y hy hnot
   exact enorm_eq_zero.mp (hy hnot)
 exact ⟨hlp,hsupp⟩
end ChartDataSec

section BoundaryPDEDefs
open Filter
open scoped Topology Classical
def h_157 (c:ChartData Ω r) (u:Form n):Form n :=
 fun J y=>if y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 then
   p58 (c.v (c.φ.symm y)) (fun I=>u I (c.φ.symm y)) J else 0
def h_158 (c:ChartData Ω r) (d:Form n):Form n :=
 fun L y=>if y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 then
   (c.β (c.φ.symm y))⁻¹ * p58 (c.v (c.φ.symm y)) (fun I=>d I (c.φ.symm y)) L else 0
def h_159 (c:ChartData Ω r) (a:Form n):Form n :=
 fun K y=>if y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 then
   (conj (c.β (c.φ.symm y)))⁻¹ * p58 (c.v (c.φ.symm y)) (fun I=>a I (c.φ.symm y)) K else 0
def P1 (c:ChartData Ω r) (M J:Idx n):ℂ :=
 -(p52 (EuclideanSpace.single c.k 1) (Pi.single J 1) M)
def P2 (c:ChartData Ω r) (M J:Idx n):ℂ :=
 p53 (EuclideanSpace.single c.k 1) (Pi.single J 1) M
def M1 (c:ChartData Ω r) (η:E n → ℝ) (L M:Idx n):E n → ℂ :=
 h_136 c.φ (h_132 η c.φ fun x =>
   (fderiv ℝ r x c.e:ℂ)*(c.β x)⁻¹ * h_141 (h_118 (c.v x)) L M)
def M2 (c:ChartData Ω r) (η:E n → ℝ) (K M:Idx n):E n → ℂ :=
 h_136 c.φ (h_132 η c.φ fun x =>
   (fderiv ℝ r x c.e:ℂ)*(conj (c.β x))⁻¹ * h_141 (h_118 (c.v x)) K M)
def A1Raw (c:ChartData Ω r) (p:Fin (n+n)) (M J:Idx n) (x:E n):ℂ :=
 let coeff:ℂ:=Sum.elim (fun _:Fin n => -(1 / 2:ℂ)) (fun _:Fin n => -(Complex.I / 2:ℂ))
   (finSumFinEquiv.symm p)
 let j:Fin n:=Sum.elim id id (finSumFinEquiv.symm p)
 coeff * ∑ L:Idx n,if j ∈ L then
   orderSign L j*h_141 (c.v x) (L.erase j) J*(c.β x)⁻¹ * h_141 (h_118 (c.v x)) L M else 0
def A1 (c:ChartData Ω r) (η:E n → ℝ) (p:Fin (n+n)) (M J:Idx n):E n → ℂ :=
 h_132 η c.φ (A1Raw c p M J)
def B1Raw (c:ChartData Ω r) (η:E n → ℝ) (M J:Idx n) (x:E n):ℂ :=
 -((fderiv ℝ r x c.e)⁻¹:ℝ) * ∑ L:Idx n,∑ j ∈ L,
   orderSign L j*h_141 (c.v x) (L.erase j) J*dbarCoeff j (M1 c η L M) x
def B1 (c:ChartData Ω r) (η:E n → ℝ) (M J:Idx n):E n → ℂ :=
 h_132 η c.φ (B1Raw c η M J)
def A2Raw (c:ChartData Ω r) (p:Fin (n+n)) (M J:Idx n) (x:E n):ℂ :=
 let coeff:ℂ:=Sum.elim (fun _:Fin n=>(1 / 2:ℂ)) (fun _:Fin n => -(Complex.I / 2:ℂ))
   (finSumFinEquiv.symm p)
 let j:Fin n:=Sum.elim id id (finSumFinEquiv.symm p)
 coeff * ∑ K:Idx n,if j ∈ K then 0 else
   orderSign K j*h_141 (c.v x) (insert j K) J*(conj (c.β x))⁻¹ * h_141 (h_118 (c.v x)) K M
def A2 (c:ChartData Ω r) (η:E n → ℝ) (p:Fin (n+n)) (M J:Idx n):E n → ℂ :=
 h_132 η c.φ (A2Raw c p M J)
def B2Raw (c:ChartData Ω r) (η:E n → ℝ) (M J:Idx n) (x:E n):ℂ :=
 ((fderiv ℝ r x c.e)⁻¹:ℝ) * ∑ K:Idx n,∑ j:Fin n,
   if j ∈ K then 0 else orderSign K j*h_141 (c.v x) (insert j K) J*dz j (M2 c η K M) x
def B2 (c:ChartData Ω r) (η:E n → ℝ) (M J:Idx n):E n → ℂ :=
 h_132 η c.φ (B2Raw c η M J)
theorem h_164 {v:E n → E n} {U:Set (E n)} (hv:ContDiffOn ℝ ∞ v U) :
   ContDiffOn ℝ ∞ (fun x=>h_118 (v x)) U:=by
 refine (contDiffOn_piLp 2).mpr fun j=>?_
 exact Complex.conjCLE.contDiff.comp_contDiffOn
   ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin n=>ℂ) j).contDiff.comp_contDiffOn hv)
theorem h_165 {r:E n → ℝ} (hr:ContDiff ℝ ∞ r) (c:ChartData Ω r) {η:E n → ℝ}
   (hη:ContDiff ℝ ∞ η) (hηcs:HasCompactSupport η) (hηsub:tsupport η ⊆ c.φ.target)
   (L M:Idx n):ContDiff ℝ ∞ (M1 c η L M) ∧ HasCompactSupport (M1 c η L M):=by
 have hf:ContDiffOn ℝ ∞ (fun x=>(fderiv ℝ r x c.e:ℂ)*(c.β x)⁻¹ *
     h_141 (h_118 (c.v x)) L M) c.φ.source:=by
   have h1:ContDiffOn ℝ ∞ (fun x=>(fderiv ℝ r x c.e:ℂ)) c.φ.source :=
     (Complex.ofRealCLM.contDiff.comp ((hr.fderiv_right (by simp)).clm_apply contDiff_const)).contDiffOn
   have h2:ContDiffOn ℝ ∞ (fun x=>(c.β x)⁻¹) c.φ.source :=
     c.hβ_cd.inv fun x hx=>(c.hgood x hx).2.1
   exact (h1.mul h2).mul (h_147 (h_164 c.hv_cd) L M)
 exact ⟨h_137 c.hφ_cd (h_133 hη hηsub c.hφs_cd hf)
     (h_135 hηcs c.φ _) ((h_134 η c.φ _).trans hηsub),
   h_139 (h_135 hηcs c.φ _)
     ((h_134 η c.φ _).trans hηsub)⟩
theorem h_166 {r:E n → ℝ} (hr:ContDiff ℝ ∞ r) (c:ChartData Ω r) {η:E n → ℝ}
   (hη:ContDiff ℝ ∞ η) (hηcs:HasCompactSupport η) (hηsub:tsupport η ⊆ c.φ.target)
   (K M:Idx n):ContDiff ℝ ∞ (M2 c η K M) ∧ HasCompactSupport (M2 c η K M):=by
 have hf:ContDiffOn ℝ ∞ (fun x=>(fderiv ℝ r x c.e:ℂ)*(conj (c.β x))⁻¹ *
     h_141 (h_118 (c.v x)) K M) c.φ.source:=by
   have h1:ContDiffOn ℝ ∞ (fun x=>(fderiv ℝ r x c.e:ℂ)) c.φ.source :=
     (Complex.ofRealCLM.contDiff.comp ((hr.fderiv_right (by simp)).clm_apply contDiff_const)).contDiffOn
   have h2:ContDiffOn ℝ ∞ (fun x=>(conj (c.β x))⁻¹) c.φ.source :=
     (Complex.conjCLE.contDiff.comp_contDiffOn c.hβ_cd).inv fun x hx =>
       map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _) |>.mpr (c.hgood x hx).2.1
   exact (h1.mul h2).mul (h_147 (h_164 c.hv_cd) K M)
 exact ⟨h_137 c.hφ_cd (h_133 hη hηsub c.hφs_cd hf)
     (h_135 hηcs c.φ _) ((h_134 η c.φ _).trans hηsub),
   h_139 (h_135 hηcs c.φ _)
     ((h_134 η c.φ _).trans hηsub)⟩
theorem h_167 (c:ChartData Ω r) {η:E n → ℝ}
   (hη:ContDiff ℝ ∞ η) (hηcs:HasCompactSupport η) (hηsub:tsupport η ⊆ c.φ.target)
   (p:Fin (n+n)) (M J:Idx n) :
   ContDiff ℝ ∞ (A1 c η p M J) ∧ HasCompactSupport (A1 c η p M J):=by
 have hf:ContDiffOn ℝ ∞ (A1Raw c p M J) c.φ.source:=by
   refine contDiffOn_const.mul (ContDiffOn.sum fun L _=>?_)
   split
   · exact ((contDiffOn_const.mul (h_147 c.hv_cd _ J)).mul
       (c.hβ_cd.inv fun x hx=>(c.hgood x hx).2.1)).mul
       (h_147 (h_164 c.hv_cd) L M)
   · exact contDiffOn_const
 exact ⟨h_133 hη hηsub c.hφs_cd hf,h_135 hηcs c.φ _⟩
theorem h_168 {r:E n → ℝ} (hr:ContDiff ℝ ∞ r) (c:ChartData Ω r) {η:E n → ℝ}
   (hη:ContDiff ℝ ∞ η) (hηcs:HasCompactSupport η) (hηsub:tsupport η ⊆ c.φ.target)
   (M J:Idx n):ContDiff ℝ ∞ (B1 c η M J) ∧ HasCompactSupport (B1 c η M J):=by
 have hf:ContDiffOn ℝ ∞ (B1Raw c η M J) c.φ.source:=by
   have hinv:ContDiffOn ℝ ∞ (fun x => -((fderiv ℝ r x c.e)⁻¹:ℝ):E n → ℂ) c.φ.source:=by
     have h1:ContDiffOn ℝ ∞ (fun x=>(fderiv ℝ r x c.e)⁻¹) c.φ.source :=
       ((hr.fderiv_right (by simp)).clm_apply contDiff_const).contDiffOn.inv
         fun x hx=>(c.hgood x hx).2.2.ne'
     exact (Complex.ofRealCLM.contDiff.comp_contDiffOn h1).neg
   refine hinv.mul (ContDiffOn.sum fun L _=>ContDiffOn.sum fun j _=>?_)
   exact (contDiffOn_const.mul (h_147 c.hv_cd _ J)).mul
     (smooth_B (h_165 hr c hη hηcs hηsub L M).1 j).contDiffOn
 exact ⟨h_133 hη hηsub c.hφs_cd hf,h_135 hηcs c.φ _⟩
theorem h_169 (c:ChartData Ω r) {η:E n → ℝ}
   (hη:ContDiff ℝ ∞ η) (hηcs:HasCompactSupport η) (hηsub:tsupport η ⊆ c.φ.target)
   (p:Fin (n+n)) (M J:Idx n) :
   ContDiff ℝ ∞ (A2 c η p M J) ∧ HasCompactSupport (A2 c η p M J):=by
 have hf:ContDiffOn ℝ ∞ (A2Raw c p M J) c.φ.source:=by
   refine contDiffOn_const.mul (ContDiffOn.sum fun K _=>?_)
   split
   · exact contDiffOn_const
   · exact ((contDiffOn_const.mul (h_147 c.hv_cd _ J)).mul
       ((Complex.conjCLE.contDiff.comp_contDiffOn c.hβ_cd).inv fun x hx =>
         map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _) |>.mpr (c.hgood x hx).2.1)).mul
       (h_147 (h_164 c.hv_cd) K M)
 exact ⟨h_133 hη hηsub c.hφs_cd hf,h_135 hηcs c.φ _⟩
theorem h_170 {r:E n → ℝ} (hr:ContDiff ℝ ∞ r) (c:ChartData Ω r) {η:E n → ℝ}
   (hη:ContDiff ℝ ∞ η) (hηcs:HasCompactSupport η) (hηsub:tsupport η ⊆ c.φ.target)
   (M J:Idx n):ContDiff ℝ ∞ (B2 c η M J) ∧ HasCompactSupport (B2 c η M J):=by
 have hf:ContDiffOn ℝ ∞ (B2Raw c η M J) c.φ.source:=by
   have hinv:ContDiffOn ℝ ∞ (fun x=>((fderiv ℝ r x c.e)⁻¹:ℝ):E n → ℂ) c.φ.source:=by
     have h1:ContDiffOn ℝ ∞ (fun x=>(fderiv ℝ r x c.e)⁻¹) c.φ.source :=
       ((hr.fderiv_right (by simp)).clm_apply contDiff_const).contDiffOn.inv
         fun x hx=>(c.hgood x hx).2.2.ne'
     exact Complex.ofRealCLM.contDiff.comp_contDiffOn h1
   refine hinv.mul (ContDiffOn.sum fun K _=>ContDiffOn.sum fun j _=>?_)
   split
   · exact contDiffOn_const
   · have hdz:ContDiff ℝ ∞ (dz j (M2 c η K M)) :=
       star_smooth (smooth_B (star_smooth (h_166 hr c hη hηcs hηsub K M).1) j)
     exact (contDiffOn_const.mul (h_147 c.hv_cd _ J)).mul hdz.contDiffOn
 exact ⟨h_133 hη hηsub c.hφs_cd hf,h_135 hηcs c.φ _⟩
end BoundaryPDEDefs

section BoundaryWeakDbar
open Filter
open scoped Topology Classical
theorem h_171 {r:E n → ℝ} (hr:Definer Ω r) (c:ChartData Ω r)
   {K₀:Set (E n)} (hK₀:IsCompact K₀) (hK₀_sub:K₀ ⊆ c.φ.source)
   {u:Form n} (hu_m:∀ I,Measurable (u I)) (hu_lp:∀ I,MemLp (u I) 2 (volume:Measure (E n)))
   (hu_supp:∀ I,∀ᵐ x:E n,x ∉ K₀ → u I x=0) :
   (∀ J,Measurable (h_157 c u J)) ∧
   (∀ J,MemLp (h_157 c u J) 2 (volume:Measure (E n))) ∧
   (∀ J,∀ᵐ y:E n,y ∉ c.φ '' K₀ → h_157 c u J y=0):=by
 have heq (J:Idx n):h_157 c u J=fun y =>
     ∑ I:Idx n,if y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 then
       h_141 (c.v (c.φ.symm y)) J I*u I (c.φ.symm y) else 0:=by
   funext y
   by_cases hy:y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0
   · simp only [h_157,if_pos hy]; exact h_142 _ _ _
   · simp [h_157,hy]
 have hterm (J I:Idx n):=h_156 hr c hK₀ hK₀_sub
   (h_147 c.hv_cd J I).continuousOn (hu_m I) (hu_lp I) (hu_supp I)
 refine ⟨fun J=>?_,fun J=>?_,fun J=>?_⟩
 · rw [heq J]
   exact Finset.measurable_sum _ fun I _ =>
     h_155 c (h_147 c.hv_cd J I).continuousOn (hu_m I)
 · rw [heq J]
   exact memLp_finsetSum _ fun I _=>(hterm J I).1
 · rw [heq J]
   have hall:=(ae_ball_iff (Finset.univ:Finset (Idx n)).countable_toSet).mpr fun I _=>(hterm J I).2
   filter_upwards [hall] with y hy hnot
   exact sum_eq_zero fun I hi=>hy I hi hnot
theorem h_172 {r:E n → ℝ} (hr:Definer Ω r) (c:ChartData Ω r)
   {K₀:Set (E n)} (hK₀:IsCompact K₀) (hK₀_sub:K₀ ⊆ c.φ.source)
   {α:E n → ℂ} (hα:ContinuousOn α c.φ.source)
   {u:Form n} (hu_m:∀ I,Measurable (u I)) (hu_lp:∀ I,MemLp (u I) 2 (volume:Measure (E n)))
   (hu_supp:∀ I,∀ᵐ x:E n,x ∉ K₀ → u I x=0) :
   (∀ L,Measurable (fun y=>if y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 then
       α (c.φ.symm y)*p58 (c.v (c.φ.symm y)) (fun I=>u I (c.φ.symm y)) L else 0)) ∧
   (∀ L,MemLp (fun y=>if y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 then
       α (c.φ.symm y)*p58 (c.v (c.φ.symm y)) (fun I=>u I (c.φ.symm y)) L else 0)
     2 (volume:Measure (E n))):=by
 have heq (L:Idx n):(fun y=>if y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 then
       α (c.φ.symm y)*p58 (c.v (c.φ.symm y)) (fun I=>u I (c.φ.symm y)) L else 0) =
     fun y=>∑ I:Idx n,if y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 then
       (α (c.φ.symm y)*h_141 (c.v (c.φ.symm y)) L I)*u I (c.φ.symm y) else 0:=by
   funext y
   by_cases hy:y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0
   · simp only [if_pos hy,h_142,mul_sum,mul_assoc]
   · simp [hy]
 refine ⟨fun L=>?_,fun L=>?_⟩
 · rw [heq L]
   exact Finset.measurable_sum _ fun I _ =>
     h_155 c (hα.mul (h_147 c.hv_cd L I).continuousOn) (hu_m I)
 · rw [heq L]
   exact memLp_finsetSum _ fun I _ =>
     (h_156 hr c hK₀ hK₀_sub (hα.mul (h_147 c.hv_cd L I).continuousOn)
       (hu_m I) (hu_lp I) (hu_supp I)).1
theorem h_173 {ι:Type} (I:Finset ι) (j:Fin n) {f:ι → E n → ℂ}
   (hf:∀ i ∈ I,ContDiff ℝ ∞ (f i)) (x:E n) :
   dbarCoeff j (fun z=>∑ i ∈ I,f i z) x=∑ i ∈ I,dbarCoeff j (f i) x:=by
 have h1:fderiv ℝ (fun z=>∑ i ∈ I,f i z) x=∑ i ∈ I,fderiv ℝ (f i) x :=
   (HasFDerivAt.fun_sum fun i hi=>((hf i hi).differentiable (by simp) x).hasFDerivAt).fderiv
 simp only [dbarCoeff,h1,FunLike.coe_sum,Finset.sum_apply,mul_sum,
   ← sum_add_distrib,Finset.sum_div]
theorem h_174 {r:E n → ℝ} (hr:ContDiff ℝ ∞ r) (c:ChartData Ω r)
   {g:E n → ℂ} (hg:ContDiff ℝ ∞ g) (j:Fin n) {x:E n} (hx:x ∈ c.φ.source) :
   dbarCoeff j (h_136 c.φ g) x =
     p87 c.e j g (c.φ x)+p69 r x j*fderiv ℝ g (c.φ x) c.e:=by
 have hev:h_136 c.φ g =ᶠ[𝓝 x] g ∘ p80 r c.e:=by
   filter_upwards [c.φ.open_source.mem_nhds hx] with z hz
   simp [h_136,hz,c.hφ_eq z hz]
 have hfd:fderiv ℝ (h_136 c.φ g) x=fderiv ℝ (g ∘ p80 r c.e) x:=hev.fderiv_eq
 have hd:dbarCoeff j (h_136 c.φ g) x=dbarCoeff j (g ∘ p80 r c.e) x:=by
   simp only [dbarCoeff,hfd]
 rw [hd,p89 hr c.e j (hg.differentiable (by simp) _),c.hφ_eq x hx,p88]
theorem h_175 {r:E n → ℝ} (hr:Definer Ω r) (c:ChartData Ω r)
   {η:E n → ℝ} (hη:ContDiff ℝ ∞ η) (hηcs:HasCompactSupport η) (hηsub:tsupport η ⊆ c.φ.target)
   {W₂:Set (E n)} (hW₂_sub:W₂ ⊆ c.φ.target) (hη1:∀ y ∈ W₂,η y=1)
   {q:ℕ} {z:formDomain Ω q}
   {K₀:Set (E n)} (hK₀:IsCompact K₀) (hK₀_sub:K₀ ⊆ c.φ.source)
   {um dm:Form n}
   (hum_ae:∀ J,(output Ω (graphForm Ω q z) J:E n → ℂ) =ᵐ[volume] um J)
   (hum_m:∀ J,Measurable (um J)) (hum_lp:∀ J,MemLp (um J) 2 volume)
   (hu_supp:∀ J,∀ᵐ x:E n,x ∉ K₀ → um J x=0)
   (hdm_ae:∀ L,(output Ω z.val.ofLp.2.ofLp.1 L:E n → ℂ) =ᵐ[volume] dm L)
   (hdm_m:∀ L,Measurable (dm L)) (hdm_lp:∀ L,MemLp (dm L) 2 volume)
   (hd_supp:∀ L,∀ᵐ x:E n,x ∉ K₀ → dm L x=0) :
   WeakHalf c.e (W₂ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}) (P1 c) (n+n) (h_148 c.he)
     (A1 c η) (B1 c η) (h_157 c um) (h_158 c dm):=by
 have hw_p:=h_171 hr c hK₀ hK₀_sub hum_m hum_lp hu_supp
 have hg_p:=h_172 hr c hK₀ hK₀_sub
   (c.hβ_cd.inv fun x hx=>(c.hgood x hx).2.1).continuousOn hdm_m hdm_lp hd_supp
 refine ⟨hw_p.1,hw_p.2.1,hg_p.1,hg_p.2,fun ψ hψ_cd hψ_cs hψ_sub=>?_⟩
 let Φ:Form n:=fun L x=>∑ M:Idx n,M1 c η L M x*h_136 c.φ (ψ M) x
 have hψ_tgt (M:Idx n):tsupport (ψ M) ⊆ c.φ.target:=(hψ_sub M).trans (inter_subset_left.trans hW₂_sub)
 have hΦ_cd (L:Idx n):ContDiff ℝ ∞ (Φ L) :=
   ContDiff.sum fun M _=>(h_165 hr.smooth c hη hηcs hηsub L M).1.mul
     (h_137 c.hφ_cd (hψ_cd M) (hψ_cs M) (hψ_tgt M))
 have hΦ_sub (L:Idx n):tsupport (Φ L) ⊆ c.φ.source ∩ Ω:=by
   have hK_tot:IsCompact (⋃ M ∈ (Finset.univ:Finset (Idx n)),c.φ.symm '' tsupport (ψ M)) :=
     Finset.univ.isCompact_biUnion fun M _ =>
       (hψ_cs M).isCompact.image_of_continuousOn (c.φ.continuousOn_symm.mono (hψ_tgt M))
   have hsub_K:tsupport (Φ L) ⊆ ⋃ M ∈ (Finset.univ:Finset (Idx n)),c.φ.symm '' tsupport (ψ M) :=
     h_143 _ hK_tot.isClosed fun M _ =>
       tsupport_mul_subset_right.trans ((h_138 (hψ_cs M) (hψ_tgt M)).trans
         (Set.subset_iUnion₂_of_subset M (Finset.mem_univ M) subset_rfl))
   refine hsub_K.trans ?_
   simp only [Set.iUnion_subset_iff]
   rintro M _ _ ⟨y,hy,rfl⟩
   have hy':=hψ_sub M hy
   exact ⟨c.φ.map_target (hW₂_sub hy'.1),(c.hΩ_tgt y (hW₂_sub hy'.1)).mpr hy'.2⟩
 have hΦ_cs (L:Idx n):HasCompactSupport (Φ L) :=
   h_146 _ fun M _ =>
     HasCompactSupport.mul_left (h_139 (hψ_cs M) (hψ_tgt M))
 have hmax_all (L:Idx n) :
     (∫ x in Ω,z.val.ofLp.2.ofLp.1 L x * Φ L x) =
       -(∑ j ∈ L,orderSign L j * ∫ x in Ω,graphForm Ω q z (L.erase j) x*dbarCoeff j (Φ L) x):=by
   by_cases hL:L.card=q+1
   · have h:=z.property.1.2.2 L hL (Φ L) (hΦ_cd L) (hΦ_cs L) ((hΦ_sub L).trans inter_subset_right)
     change test Ω (Φ L) (z.val.ofLp.2.ofLp.1 L) = _ at h
     rw [test_apply ((hΦ_cd L).continuous.memLp_of_hasCompactSupport (hΦ_cs L)) EventuallyEq.rfl,rhs_sum] at h
     rw [h]; congr 1
     refine fSC fun j _=>?_
     change orderSign L j*test Ω (dbarCoeff j (Φ L)) (graphForm Ω q z (L.erase j)) = _
     rw [test_apply (test_deriv Ω (hΦ_cd L) (hΦ_cs L) j) EventuallyEq.rfl]
   · have hl:(∫ x in Ω,z.val.ofLp.2.ofLp.1 L x * Φ L x)=0:=by
       have hd0:z.val.ofLp.2.ofLp.1 L=0:=z.property.1.2.1 L hL
       rw [hd0]
       refine integral_eq_zero_of_ae ?_
       filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx; rw [hx]; simp
     have hr':(∑ j ∈ L,orderSign L j * ∫ x in Ω,graphForm Ω q z (L.erase j) x*dbarCoeff j (Φ L) x)=0:=by
       refine sum_eq_zero fun j hj=>?_
       have hc:(L.erase j).card ≠ q:=by
         rw [Finset.card_erase_of_mem hj]; have:=Finset.card_pos.mpr ⟨j,hj⟩; omega
       have hu0:graphForm Ω q z (L.erase j)=0:=z.property.1.1 _ hc
       rw [hu0]
       have hi0:(∫ x in Ω,(0:ScalarL2 Ω) x*dbarCoeff j (Φ L) x)=0:=by
         refine integral_eq_zero_of_ae ?_
         filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx; rw [hx]; simp
       rw [hi0,mul_zero]
     rw [hl,hr',neg_zero]
 have hs_m:MeasurableSet (c.φ.source ∩ Ω):=c.φ.open_source.measurableSet.inter hr.openSet.measurableSet
 have ht_m:MeasurableSet (c.φ.target ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}) :=
   c.φ.open_target.measurableSet.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet
 have hrhs_eq:(∑ M,∫ y:E n,h_158 c dm M y * ψ M y) =
     ∑ L,∫ x in Ω,z.val.ofLp.2.ofLp.1 L x * Φ L x:=by
   have h1 (M:Idx n):(∫ y:E n,h_158 c dm M y * ψ M y) =
       ∫ x in c.φ.source ∩ Ω,(fderiv ℝ r x c.e:ℂ) *
         ((c.β x)⁻¹ * p58 (c.v x) (fun L=>dm L x) M) * ψ M (c.φ x):=by
     have hsub_int:(∫ y:E n,h_158 c dm M y * ψ M y) =
         ∫ y in c.φ '' (c.φ.source ∩ Ω),h_158 c dm M y * ψ M y:=by
       rw [image_source_inter_Ω c,← integral_indicator ht_m]
       refine iCA (evA fun y=>?_)
       by_cases hy:y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 <;> simp [h_158,hy]
     rw [hsub_int,h_140 hr.smooth c.he c.hφ_eq (fun x hx=>(c.hgood x hx).2.2)
       inter_subset_left hs_m]
     refine sICF hs_m fun x hx=>?_
     have hxt:c.φ x ∈ c.φ.target ∧ ⟪c.e,c.φ x⟫_ℝ < 0:=⟨c.φ.map_source hx.1,(c.hΩ_src x hx.1).mp hx.2⟩
     simp only [h_158,if_pos hxt,c.φ.left_inv hx.1]
     ring
   have h2 (L:Idx n):(∫ x in Ω,z.val.ofLp.2.ofLp.1 L x * Φ L x) =
       ∫ x in c.φ.source ∩ Ω,dm L x * Φ L x:=by
     have hrest:(∫ x in Ω,z.val.ofLp.2.ofLp.1 L x * Φ L x)=∫ x in Ω,dm L x * Φ L x:=by
       refine setIntegral_congr_ae hr.openSet.measurableSet ?_
       filter_upwards [(ae_restrict_iff' hr.openSet.measurableSet).mp
         (output_rep hr.openSet.measurableSet z.val.ofLp.2.ofLp.1 L),hdm_ae L] with x h1' h2' hxΩ
       rw [← h2',h1' hxΩ]
     rw [hrest,← integral_indicator hr.openSet.measurableSet,← integral_indicator hs_m]
     refine iCA (evA fun x=>?_)
     by_cases hx:x ∈ c.φ.source ∩ Ω
     · simp [hx,hx.2]
     · have h0:Φ L x=0:=zNT fun hm=>hx (hΦ_sub L hm)
       by_cases hΩ:x ∈ Ω <;> simp [hx,hΩ,h0]
   simp_rw [h1,h2]
   have hi_dm (L M:Idx n):IntegrableOn (fun x=>dm L x*(M1 c η L M x*h_136 c.φ (ψ M) x))
       (c.φ.source ∩ Ω) volume :=
     (hdm_lp L).integrable_mul (((h_165 hr.smooth c hη hηcs hηsub L M).1.continuous.mul
       (h_137 c.hφ_cd (hψ_cd M) (hψ_cs M) (hψ_tgt M)).continuous).memLp_of_hasCompactSupport (p:=2)
         (HasCompactSupport.mul_left (h_139 (hψ_cs M) (hψ_tgt M)))) |>.integrableOn
   have hi_M (M:Idx n):IntegrableOn (fun x=>(fderiv ℝ r x c.e:ℂ) *
       ((c.β x)⁻¹ * p58 (c.v x) (fun L=>dm L x) M) * ψ M (c.φ x)) (c.φ.source ∩ Ω) volume:=by
     have heq_f:EqOn (fun x=>(fderiv ℝ r x c.e:ℂ) *
         ((c.β x)⁻¹ * p58 (c.v x) (fun L=>dm L x) M) * ψ M (c.φ x))
         (fun x=>∑ L:Idx n,dm L x*(M1 c η L M x*h_136 c.φ (ψ M) x)) (c.φ.source ∩ Ω):=by
       intro x hx
       by_cases hW:c.φ x ∈ W₂
       · have hM1 (L:Idx n):M1 c η L M x=(fderiv ℝ r x c.e:ℂ)*(c.β x)⁻¹ * h_141 (h_118 (c.v x)) L M:=by
           simp [M1,h_136,h_132,hx.1,c.φ.map_source hx.1,c.φ.left_inv hx.1,hη1 _ hW]
         have htr:=h_121 (c.v x) (fun L=>dm L x) (Pi.single M 1)
         simp only [Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at htr
         simp only [h_136,if_pos hx.1,hM1]
         calc (fderiv ℝ r x c.e:ℂ)*((c.β x)⁻¹ * p58 (c.v x) (fun L=>dm L x) M) * ψ M (c.φ x)
             = (fderiv ℝ r x c.e:ℂ)*(c.β x)⁻¹ * ψ M (c.φ x) *
                 (∑ L,dm L x*h_141 (h_118 (c.v x)) L M):=by rw [htr]; simp only [h_141]; ring
           _ = ∑ L,dm L x*((fderiv ℝ r x c.e:ℂ)*(c.β x)⁻¹ * h_141 (h_118 (c.v x)) L M * ψ M (c.φ x)):=by
                 rw [mul_sum]; refine fSC fun L _=>by ring
       · have h0:ψ M (c.φ x)=0:=zNT fun hm=>hW (hψ_sub M hm).1
         simp [h_136,hx.1,h0]
     exact IntegrableOn.congr_fun (iFS (Finset.univ:Finset (Idx n)) fun L _=>hi_dm L M) heq_f.symm hs_m
   rw [← integral_finsetSum _ fun M _=>hi_M M,
     ← integral_finsetSum _ fun L _=>show IntegrableOn (fun x=>dm L x * Φ L x) (c.φ.source ∩ Ω) volume from
       IntegrableOn.congr_fun (iFS (Finset.univ:Finset (Idx n)) fun M _=>hi_dm L M)
         (fun x _=>by simp only [Φ,mul_sum]) hs_m]
   refine sICF hs_m fun x hx=>?_
   simp only [Φ,mul_sum]
   rw [sum_comm]
   refine fSC fun M _=>?_
   by_cases hW:c.φ x ∈ W₂
   · have hM1 (L:Idx n):M1 c η L M x=(fderiv ℝ r x c.e:ℂ)*(c.β x)⁻¹ * h_141 (h_118 (c.v x)) L M:=by
       simp [M1,h_136,h_132,hx.1,c.φ.map_source hx.1,c.φ.left_inv hx.1,hη1 _ hW]
     have htr:=h_121 (c.v x) (fun L=>dm L x) (Pi.single M 1)
     simp only [Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at htr
     simp only [h_136,if_pos hx.1,hM1]
     calc (fderiv ℝ r x c.e:ℂ)*((c.β x)⁻¹ * p58 (c.v x) (fun L=>dm L x) M) * ψ M (c.φ x)
         = (fderiv ℝ r x c.e:ℂ)*(c.β x)⁻¹ * ψ M (c.φ x) *
             (∑ L,dm L x*h_141 (h_118 (c.v x)) L M):=by rw [htr]; simp only [h_141]; ring
       _ = ∑ L,dm L x*((fderiv ℝ r x c.e:ℂ)*(c.β x)⁻¹ * h_141 (h_118 (c.v x)) L M * ψ M (c.φ x)):=by
             rw [mul_sum]; refine fSC fun L _=>by ring
   · have h0:ψ M (c.φ x)=0:=zNT fun hm=>hW (hψ_sub M hm).1
     simp [h_136,hx.1,h0]
 rw [hrhs_eq]
 have hsum_max:(∑ L,∫ x in Ω,z.val.ofLp.2.ofLp.1 L x * Φ L x) =
     ∫ x in c.φ.source ∩ Ω, -(∑ L,∑ j ∈ L,orderSign L j*um (L.erase j) x*dbarCoeff j (Φ L) x):=by
   simp_rw [hmax_all]
   have hterm (L:Idx n) (j:Fin n) :
       (∫ x in Ω,graphForm Ω q z (L.erase j) x*dbarCoeff j (Φ L) x) =
         ∫ x in c.φ.source ∩ Ω,um (L.erase j) x*dbarCoeff j (Φ L) x:=by
     have h1:(∫ x in Ω,graphForm Ω q z (L.erase j) x*dbarCoeff j (Φ L) x) =
         ∫ x in Ω,um (L.erase j) x*dbarCoeff j (Φ L) x:=by
       refine setIntegral_congr_ae hr.openSet.measurableSet ?_
       filter_upwards [(ae_restrict_iff' hr.openSet.measurableSet).mp
         (output_rep hr.openSet.measurableSet (graphForm Ω q z) (L.erase j)),hum_ae (L.erase j)]
         with x h1' h2' hxΩ
       rw [← h2',h1' hxΩ]
     rw [h1,← integral_indicator hr.openSet.measurableSet,← integral_indicator hs_m]
     refine iCA (evA fun x=>?_)
     by_cases hx:x ∈ c.φ.source ∩ Ω
     · simp [hx,hx.2]
     · have h0:dbarCoeff j (Φ L) x=0:=by
         simp [dbarCoeff,fdNT fun hm=>hx (hΦ_sub L hm)]
       by_cases hΩ:x ∈ Ω <;> simp [hx,hΩ,h0]
   simp_rw [hterm,← integral_const_mul]
   have hi_u (L:Idx n) (j:Fin n):IntegrableOn (fun x=>orderSign L j*(um (L.erase j) x*dbarCoeff j (Φ L) x))
       (c.φ.source ∩ Ω) volume :=
     (((hum_lp (L.erase j)).integrable_mul ((smooth_B (hΦ_cd L) j).continuous.memLp_of_hasCompactSupport (p:=2)
       ((hΦ_cs L).mono' fun x hx=>by by_contra hm; exact hx (by simp [dbarCoeff,fdNT hm])))).const_mul _).integrableOn
   rw [sum_neg_distrib,integral_neg]
   congr 1
   have h1 (L:Idx n):(∑ j ∈ L,∫ a in c.φ.source ∩ Ω,orderSign L j*(um (L.erase j) a*dbarCoeff j (Φ L) a)) =
       ∫ a in c.φ.source ∩ Ω,∑ j ∈ L,orderSign L j*(um (L.erase j) a*dbarCoeff j (Φ L) a) :=
     (integral_finsetSum L fun j _=>hi_u L j).symm
   simp_rw [h1]
   rw [← integral_finsetSum Finset.univ fun L _=>iFS L fun j _=>hi_u L j]
   refine sICF hs_m fun x _=>fSC fun L _=>fSC fun j _=>by ring
 rw [hsum_max]
 have hlhs_change (M:Idx n) :
     (∫ y:E n,((∑ J,P1 c M J*h_157 c um J y)*fderiv ℝ (ψ M) y c.e +
       (∑ p:Fin (n+n),∑ J,A1 c η p M J y*h_157 c um J y*fderiv ℝ (ψ M) y (h_148 c.he p).val) +
       ∑ J,B1 c η M J y*h_157 c um J y * ψ M y)) =
     ∫ x in c.φ.source ∩ Ω,(fderiv ℝ r x c.e:ℂ) *
       ((∑ J,P1 c M J*h_157 c um J (c.φ x))*fderiv ℝ (ψ M) (c.φ x) c.e +
        (∑ p:Fin (n+n),∑ J,A1 c η p M J (c.φ x)*h_157 c um J (c.φ x) *
           fderiv ℝ (ψ M) (c.φ x) (h_148 c.he p).val) +
        ∑ J,B1 c η M J (c.φ x)*h_157 c um J (c.φ x) * ψ M (c.φ x)):=by
   have hsub:(∫ y:E n,((∑ J,P1 c M J*h_157 c um J y)*fderiv ℝ (ψ M) y c.e +
       (∑ p:Fin (n+n),∑ J,A1 c η p M J y*h_157 c um J y*fderiv ℝ (ψ M) y (h_148 c.he p).val) +
       ∑ J,B1 c η M J y*h_157 c um J y * ψ M y)) =
       ∫ y in c.φ '' (c.φ.source ∩ Ω),((∑ J,P1 c M J*h_157 c um J y)*fderiv ℝ (ψ M) y c.e +
       (∑ p:Fin (n+n),∑ J,A1 c η p M J y*h_157 c um J y*fderiv ℝ (ψ M) y (h_148 c.he p).val) +
       ∑ J,B1 c η M J y*h_157 c um J y * ψ M y):=by
     rw [image_source_inter_Ω c,← integral_indicator ht_m]
     refine iCA (evA fun y=>?_)
     by_cases hy:y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 <;> simp [h_157,hy]
   rw [hsub,h_140 hr.smooth c.he c.hφ_eq (fun x hx=>(c.hgood x hx).2.2)
     inter_subset_left hs_m]
 simp_rw [hlhs_change]
 have hpt (x:E n) (hx:x ∈ c.φ.source ∩ Ω) :
     (∑ M:Idx n,(fderiv ℝ r x c.e:ℂ) *
       ((∑ J,P1 c M J*h_157 c um J (c.φ x))*fderiv ℝ (ψ M) (c.φ x) c.e +
        (∑ p:Fin (n+n),∑ J,A1 c η p M J (c.φ x)*h_157 c um J (c.φ x) *
           fderiv ℝ (ψ M) (c.φ x) (h_148 c.he p).val) +
        ∑ J,B1 c η M J (c.φ x)*h_157 c um J (c.φ x) * ψ M (c.φ x))) =
     -(∑ L,∑ j ∈ L,orderSign L j*um (L.erase j) x*dbarCoeff j (Φ L) x):=by
   have hx_tgt:c.φ x ∈ c.φ.target ∧ ⟪c.e,c.φ x⟫_ℝ < 0:=⟨c.φ.map_source hx.1,(c.hΩ_src x hx.1).mp hx.2⟩
   have hw_eq (J:Idx n):h_157 c um J (c.φ x)=p58 (c.v x) (fun I=>um I x) J:=by
     simp [h_157,hx_tgt,c.φ.left_inv hx.1]
   have hu_rec (I:Idx n):um I x=∑ J,h_141 (c.v x) I J*h_157 c um J (c.φ x):=by
     simp_rw [hw_eq,← h_142]
     exact (congrFun (p65 (c.hgood x hx.1).1 (fun K=>um K x)) I).symm
   have hdΦ (L:Idx n) (j:Fin n):dbarCoeff j (Φ L) x =
       ∑ M,(dbarCoeff j (M1 c η L M) x * ψ M (c.φ x) +
         M1 c η L M x*(p87 c.e j (ψ M) (c.φ x)+p69 r x j*fderiv ℝ (ψ M) (c.φ x) c.e)):=by
     rw [h_173 _ j (fun M _=>(h_165 hr.smooth c hη hηcs hηsub L M).1.mul
       (h_137 c.hφ_cd (hψ_cd M) (hψ_cs M) (hψ_tgt M)))]
     refine fSC fun M _=>?_
     rw [B_mul (h_165 hr.smooth c hη hηcs hηsub L M).1
       (h_137 c.hφ_cd (hψ_cd M) (hψ_cs M) (hψ_tgt M)) j,
       h_174 hr.smooth c (hψ_cd M) j hx.1]
     simp [h_136,hx.1]
   simp_rw [hdΦ,mul_sum]
   have hsw:(∑ L:Idx n,∑ j ∈ L,∑ M:Idx n,
       orderSign L j*um (L.erase j) x*(dbarCoeff j (M1 c η L M) x * ψ M (c.φ x) +
         M1 c η L M x*(p87 c.e j (ψ M) (c.φ x)+p69 r x j*fderiv ℝ (ψ M) (c.φ x) c.e))) =
       ∑ M:Idx n,∑ L:Idx n,∑ j ∈ L,
       orderSign L j*um (L.erase j) x*(dbarCoeff j (M1 c η L M) x * ψ M (c.φ x) +
         M1 c η L M x*(p87 c.e j (ψ M) (c.φ x)+p69 r x j*fderiv ℝ (ψ M) (c.φ x) c.e)):=by
     have h1 (L:Idx n):(∑ j ∈ L,∑ M:Idx n,
         orderSign L j*um (L.erase j) x*(dbarCoeff j (M1 c η L M) x * ψ M (c.φ x) +
           M1 c η L M x*(p87 c.e j (ψ M) (c.φ x)+p69 r x j*fderiv ℝ (ψ M) (c.φ x) c.e))) =
         ∑ M:Idx n,∑ j ∈ L,
         orderSign L j*um (L.erase j) x*(dbarCoeff j (M1 c η L M) x * ψ M (c.φ x) +
           M1 c η L M x*(p87 c.e j (ψ M) (c.φ x)+p69 r x j*fderiv ℝ (ψ M) (c.φ x) c.e)) :=
       sum_comm
     simp_rw [h1]; exact sum_comm
   rw [hsw,← sum_neg_distrib]
   refine fSC fun M _=>?_
   by_cases hW:c.φ x ∈ W₂
   · have hηx:η (c.φ x)=1:=hη1 _ hW
     have hM1 (L:Idx n):M1 c η L M x=(fderiv ℝ r x c.e:ℂ)*(c.β x)⁻¹ * h_141 (h_118 (c.v x)) L M:=by
       simp [M1,h_136,h_132,hx.1,hx_tgt.1,c.φ.left_inv hx.1,hηx]
     have hnorm_term:(fderiv ℝ r x c.e:ℂ)*(∑ J,P1 c M J*h_157 c um J (c.φ x))*fderiv ℝ (ψ M) (c.φ x) c.e =
         -(∑ L,∑ j ∈ L,orderSign L j*um (L.erase j) x*(M1 c η L M x*(p69 r x j*fderiv ℝ (ψ M) (c.φ x) c.e))):=by
       have hPsum:(∑ J,P1 c M J*h_157 c um J (c.φ x)) =
           -(p52 (EuclideanSpace.single c.k 1) (fun J=>h_157 c um J (c.φ x)) M):=by
         simp only [P1,neg_mul,sum_neg_distrib,p52,sum_mul]
         congr 1
         rw [sum_comm]
         refine fSC fun i _=>?_
         unfold p48
         split
         · rename_i hi
           rw [Finset.sum_eq_single (M.erase i)]
           · simp
           · intro J _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
           · simp
         · simp
       have hhext:p58 (c.v x) (p52 (p69 r x) (fun I=>um I x)) M =
           c.β x*p52 (EuclideanSpace.single c.k 1) (fun J=>h_157 c um J (c.φ x)) M:=by
         have h1:(fun I=>um I x)=p58 (c.v x) (fun J=>h_157 c um J (c.φ x)):=by
           funext I; rw [h_142]; exact hu_rec I
         rw [h1,c.hext x hx.1]
         have hlin:p58 (c.v x) (fun L=>c.β x*p58 (c.v x) (p52 (EuclideanSpace.single c.k 1)
             (fun J=>h_157 c um J (c.φ x))) L) M =
             c.β x*p58 (c.v x) (p58 (c.v x) (p52 (EuclideanSpace.single c.k 1)
             (fun J=>h_157 c um J (c.φ x)))) M:=by
           simp only [h_142,mul_sum]; refine fSC fun L _=>by ring
         rw [hlin,p65 (c.hgood x hx.1).1]
       have htr:=h_121 (c.v x) (p52 (p69 r x) (fun I=>um I x)) (Pi.single M 1)
       simp only [Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at htr
       have hext_L (L:Idx n):p52 (p69 r x) (fun I=>um I x) L =
           ∑ j ∈ L,orderSign L j*um (L.erase j) x*p69 r x j:=by
         simp only [p52,p48]
         have:(∑ j:Fin n,p69 r x j*if j ∈ L then orderSign L j*um (L.erase j) x else 0) =
             ∑ j:Fin n,if j ∈ L then orderSign L j*um (L.erase j) x*p69 r x j else 0 :=
           fSC fun j _=>by split <;> ring
         rw [this,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
       rw [hPsum]
       have hβnz:c.β x ≠ 0:=(c.hgood x hx.1).2.1
       calc (fderiv ℝ r x c.e:ℂ) * -(p52 (EuclideanSpace.single c.k 1) (fun J=>h_157 c um J (c.φ x)) M) *
             fderiv ℝ (ψ M) (c.φ x) c.e
           = -((fderiv ℝ r x c.e:ℂ)*(c.β x)⁻¹ * (c.β x*p52 (EuclideanSpace.single c.k 1)
               (fun J=>h_157 c um J (c.φ x)) M)*fderiv ℝ (ψ M) (c.φ x) c.e):=by
               field_simp [hβnz]
         _ = -((fderiv ℝ r x c.e:ℂ)*(c.β x)⁻¹ *
               (∑ L,p52 (p69 r x) (fun I=>um I x) L*h_141 (h_118 (c.v x)) L M) *
               fderiv ℝ (ψ M) (c.φ x) c.e):=by rw [← hhext,htr]; rfl
         _ = -(∑ L,∑ j ∈ L,orderSign L j*um (L.erase j) x *
               (M1 c η L M x*(p69 r x j*fderiv ℝ (ψ M) (c.φ x) c.e))):=by
               congr 1; simp_rw [hext_L,hM1,mul_sum,sum_mul,mul_sum]
               refine fSC fun L _=>?_
               rw [sum_mul]; refine fSC fun j _=>by ring
     have htan_term:(fderiv ℝ r x c.e:ℂ)*(∑ p:Fin (n+n),∑ J,
           A1 c η p M J (c.φ x)*h_157 c um J (c.φ x)*fderiv ℝ (ψ M) (c.φ x) (h_148 c.he p).val) =
         -(∑ L,∑ j ∈ L,orderSign L j*um (L.erase j) x*(M1 c η L M x*p87 c.e j (ψ M) (c.φ x))):=by
       rw [h_149]
       simp only [A1,A1Raw,h_148,h_132,if_pos hx_tgt.1,c.φ.left_inv hx.1,hηx,
         Complex.ofReal_one,one_mul,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,id_eq]
       have hstep (c0:ℂ) (d:Fin n → ℂ) :
           (fderiv ℝ r x c.e:ℂ)*(∑ j:Fin n,∑ J,
             (c0 * ∑ L:Idx n,if j ∈ L then orderSign L j*h_141 (c.v x) (L.erase j) J *
               (c.β x)⁻¹ * h_141 (h_118 (c.v x)) L M else 0)*h_157 c um J (c.φ x)*d j) =
           c0 * ∑ L:Idx n,∑ j ∈ L,orderSign L j*um (L.erase j) x*(M1 c η L M x*d j):=by
         simp_rw [hu_rec,hM1]
         calc (fderiv ℝ r x c.e:ℂ)*(∑ j:Fin n,∑ J,
               (c0 * ∑ L:Idx n,if j ∈ L then orderSign L j*h_141 (c.v x) (L.erase j) J *
                 (c.β x)⁻¹ * h_141 (h_118 (c.v x)) L M else 0)*h_157 c um J (c.φ x)*d j)
             = c0 * ∑ j:Fin n,∑ J,∑ L:Idx n,if j ∈ L then
                 orderSign L j*(h_141 (c.v x) (L.erase j) J*h_157 c um J (c.φ x)) *
                   ((fderiv ℝ r x c.e:ℂ)*(c.β x)⁻¹ * h_141 (h_118 (c.v x)) L M*d j) else 0:=by
                 rw [mul_sum,mul_sum]
                 refine fSC fun j _=>?_
                 rw [mul_sum,mul_sum]
                 refine fSC fun J _=>?_
                 simp_rw [mul_sum,sum_mul,mul_sum]
                 refine fSC fun L _=>by split <;> ring
           _ = c0 * ∑ L:Idx n,∑ j:Fin n,if j ∈ L then
                 orderSign L j*(∑ J,h_141 (c.v x) (L.erase j) J*h_157 c um J (c.φ x)) *
                   ((fderiv ℝ r x c.e:ℂ)*(c.β x)⁻¹ * h_141 (h_118 (c.v x)) L M*d j) else 0:=by
                 congr 1
                 rw [sum_comm (s:=Finset.univ) (t:=Finset.univ)]
                 have hsw1 (j:Fin n):(∑ J:Idx n,∑ L:Idx n,if j ∈ L then
                     orderSign L j*(h_141 (c.v x) (L.erase j) J*h_157 c um J (c.φ x)) *
                       ((fderiv ℝ r x c.e:ℂ)*(c.β x)⁻¹ * h_141 (h_118 (c.v x)) L M*d j) else 0) =
                     ∑ L:Idx n,if j ∈ L then
                       orderSign L j*(∑ J,h_141 (c.v x) (L.erase j) J*h_157 c um J (c.φ x)) *
                         ((fderiv ℝ r x c.e:ℂ)*(c.β x)⁻¹ * h_141 (h_118 (c.v x)) L M*d j) else 0:=by
                   rw [sum_comm]
                   refine fSC fun L _=>by
                     split
                     · simp_rw [mul_sum,sum_mul]
                     · simp
                 rw [sum_comm]; simp_rw [hsw1]; exact sum_comm
           _ = c0 * ∑ L:Idx n,∑ j ∈ L,orderSign L j *
                 (∑ J,h_141 (c.v x) (L.erase j) J*h_157 c um J (c.φ x)) *
                 ((fderiv ℝ r x c.e:ℂ)*(c.β x)⁻¹ * h_141 (h_118 (c.v x)) L M*d j):=by
                 congr 1; refine fSC fun L _=>by
                   rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
       rw [mul_add,hstep,hstep]
       simp only [p87,mul_sum,← sum_add_distrib,← sum_neg_distrib]
       refine fSC fun L _=>fSC fun j _=>by ring
     have hB_term:(fderiv ℝ r x c.e:ℂ)*(∑ J,B1 c η M J (c.φ x)*h_157 c um J (c.φ x) * ψ M (c.φ x)) =
         -(∑ L,∑ j ∈ L,orderSign L j*um (L.erase j) x*(dbarCoeff j (M1 c η L M) x * ψ M (c.φ x))):=by
       simp only [B1,B1Raw,h_132,if_pos hx_tgt.1,c.φ.left_inv hx.1,hηx,Complex.ofReal_one,one_mul]
       have hjn:(fderiv ℝ r x c.e:ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (c.hgood x hx.1).2.2.ne'
       have hinv:(fderiv ℝ r x c.e:ℂ) * -((fderiv ℝ r x c.e)⁻¹:ℝ)=-1:=by
         rw [Complex.ofReal_inv]; field_simp [hjn]
       simp_rw [hu_rec]
       calc (fderiv ℝ r x c.e:ℂ)*(∑ J, -((fderiv ℝ r x c.e)⁻¹:ℝ) *
             (∑ L,∑ j ∈ L,orderSign L j*h_141 (c.v x) (L.erase j) J*dbarCoeff j (M1 c η L M) x) *
             h_157 c um J (c.φ x) * ψ M (c.φ x))
           = -(∑ J,∑ L,∑ j ∈ L,orderSign L j*(h_141 (c.v x) (L.erase j) J*h_157 c um J (c.φ x)) *
               (dbarCoeff j (M1 c η L M) x * ψ M (c.φ x))):=by
               rw [mul_sum,← sum_neg_distrib]
               refine fSC fun J _=>?_
               have h1:(fderiv ℝ r x c.e:ℂ)*(-((fderiv ℝ r x c.e)⁻¹:ℝ) *
                   (∑ L,∑ j ∈ L,orderSign L j*h_141 (c.v x) (L.erase j) J*dbarCoeff j (M1 c η L M) x) *
                   h_157 c um J (c.φ x) * ψ M (c.φ x)) =
                   -((∑ L,∑ j ∈ L,orderSign L j*h_141 (c.v x) (L.erase j) J*dbarCoeff j (M1 c η L M) x) *
                   h_157 c um J (c.φ x) * ψ M (c.φ x)):=by
                 calc _ = ((fderiv ℝ r x c.e:ℂ) * -((fderiv ℝ r x c.e)⁻¹:ℝ)) *
                       ((∑ L,∑ j ∈ L,orderSign L j*h_141 (c.v x) (L.erase j) J*dbarCoeff j (M1 c η L M) x) *
                       h_157 c um J (c.φ x) * ψ M (c.φ x)):=by ring
                   _ = _:=by rw [hinv]; ring
               rw [h1]; congr 1; simp_rw [sum_mul]
               refine fSC fun L _=>fSC fun j _=>by ring
         _ = -(∑ L,∑ j ∈ L,orderSign L j*(∑ J,h_141 (c.v x) (L.erase j) J*h_157 c um J (c.φ x)) *
               (dbarCoeff j (M1 c η L M) x * ψ M (c.φ x))):=by
               congr 1; rw [sum_comm]
               refine fSC fun L _=>?_
               rw [sum_comm]
               refine fSC fun j _=>by simp_rw [mul_sum,sum_mul]
     rw [mul_add,mul_add,← mul_assoc,hnorm_term,htan_term,hB_term]
     have hsplit (a b c':Idx n → Fin n → ℂ) :
         (-(∑ L,∑ j ∈ L,a L j) + -(∑ L,∑ j ∈ L,b L j)) + -(∑ L,∑ j ∈ L,c' L j) =
         -(∑ L,∑ j ∈ L,(c' L j+(b L j+a L j))):=by
       simp only [← neg_add,← sum_add_distrib]
       congr 1; refine fSC fun L _=>fSC fun j _=>by ring
     rw [hsplit]
     congr 1; refine fSC fun L _=>fSC fun j _=>by ring
   · have h0:ψ M (c.φ x)=0:=zNT fun hm=>hW (hψ_sub M hm).1
     have hd0:fderiv ℝ (ψ M) (c.φ x)=0:=fdNT fun hm=>hW (hψ_sub M hm).1
     simp [h0,hd0,p87]
 have hi_tot (M:Idx n):IntegrableOn (fun x=>(fderiv ℝ r x c.e:ℂ) *
     ((∑ J,P1 c M J*h_157 c um J (c.φ x))*fderiv ℝ (ψ M) (c.φ x) c.e +
      (∑ p:Fin (n+n),∑ J,A1 c η p M J (c.φ x)*h_157 c um J (c.φ x) *
         fderiv ℝ (ψ M) (c.φ x) (h_148 c.he p).val) +
      ∑ J,B1 c η M J (c.φ x)*h_157 c um J (c.φ x) * ψ M (c.φ x))) (c.φ.source ∩ Ω) volume:=by
   have hψ_lp:MemLp (ψ M) 2 volume:=(hψ_cd M).continuous.memLp_of_hasCompactSupport (hψ_cs M)
   have hD_lp (u:E n):MemLp (fun y=>fderiv ℝ (ψ M) y u) 2 volume :=
     (((hψ_cd M).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
       ((hψ_cs M).fderiv_apply ℝ u)
   have hi_y:IntegrableOn (fun y=>(∑ J,P1 c M J*h_157 c um J y)*fderiv ℝ (ψ M) y c.e +
       (∑ p:Fin (n+n),∑ J,A1 c η p M J y*h_157 c um J y*fderiv ℝ (ψ M) y (h_148 c.he p).val) +
       ∑ J,B1 c η M J y*h_157 c um J y * ψ M y) (c.φ '' (c.φ.source ∩ Ω)) volume:=by
     refine (((memLp_finsetSum _ fun J _=>(hw_p.2.1 J).const_mul (P1 c M J)).integrable_mul (hD_lp c.e)).add
       (iFS _ fun p _=>iFS _ fun J _=>?_)).add
       (iFS _ fun J _=>?_) |>.integrableOn
     · obtain ⟨C,_,hC⟩:=h_128 (h_167 c hη hηcs hηsub p M J).1 (h_167 c hη hηcs hηsub p M J).2
       exact ((hw_p.2.1 J).of_le_mul (c:=C)
         ((h_167 c hη hηcs hηsub p M J).1.continuous.measurable.aestronglyMeasurable.mul (hw_p.2.1 J).aestronglyMeasurable)
         (evA fun y=>by dsimp only [Pi.mul_apply]; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC y) (nNN _))).integrable_mul
           (hD_lp (h_148 c.he p).val)
     · obtain ⟨C,_,hC⟩:=h_128 (h_168 hr.smooth c hη hηcs hηsub M J).1 (h_168 hr.smooth c hη hηcs hηsub M J).2
       exact ((hw_p.2.1 J).of_le_mul (c:=C)
         ((h_168 hr.smooth c hη hηcs hηsub M J).1.continuous.measurable.aestronglyMeasurable.mul (hw_p.2.1 J).aestronglyMeasurable)
         (evA fun y=>by dsimp only [Pi.mul_apply]; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC y) (nNN _))).integrable_mul hψ_lp
   have hder:∀ x ∈ c.φ.source ∩ Ω,HasFDerivWithinAt c.φ (fderiv ℝ (p80 r c.e) x) (c.φ.source ∩ Ω) x:=fun x hx=>by
     have heq:c.φ =ᶠ[𝓝 x] p80 r c.e:=by
       filter_upwards [c.φ.open_source.mem_nhds hx.1] with z hz; exact c.hφ_eq z hz
     exact ((p83 hr.smooth c.e x).congr_of_eventuallyEq heq |>.congr_fderiv
       (p83 hr.smooth c.e x).fderiv.symm).hasFDerivWithinAt
   have hchg:=(MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
     (μ:=(volume:Measure (E n))) hs_m hder (c.φ.injOn.mono inter_subset_left) _).mp hi_y
   refine hchg.congr_fun (fun x hx=>?_) hs_m
   dsimp only
   rw [h_117 hr.smooth c.he x,abs_of_pos (c.hgood x hx.1).2.2,Complex.real_smul]
 rw [← integral_finsetSum _ fun M _=>hi_tot M]
 exact sICF hs_m hpt
end BoundaryWeakDbar

section BoundaryWeakAdj
open Filter
open scoped Topology Classical
theorem h_176 {f:E n → ℂ} {j:Fin n} {x:E n}
   (hx:x ∉ tsupport f):dz j f x=0:=by
 have hnt:x ∉ tsupport (star f):=fun hm=>hx (h_144 hm)
 unfold dz; simp [dbarCoeff,fdNT hnt]
theorem h_177 {f g:E n → ℂ} (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) (j:Fin n) (x:E n) :
   dz j (fun z=>f z*g z) x=dz j f x*g x+f x*dz j g x:=by
 have hst:star (fun z=>f z*g z)=fun z=>star f z*star g z:=by
   funext z; simp [Pi.star_apply]
 change conj (dbarCoeff j (star (fun z=>f z*g z)) x) =
   conj (dbarCoeff j (star f) x)*g x+f x*conj (dbarCoeff j (star g) x)
 rw [hst,B_mul (star_smooth hf) (star_smooth hg) j,map_add,map_mul,map_mul]
 simp only [Pi.star_apply,RCLike.star_def,starRingEnd_self_apply]
theorem h_178 {r:E n → ℝ} (hr:ContDiff ℝ ∞ r) (c:ChartData Ω r)
   {g:E n → ℂ} (hg:ContDiff ℝ ∞ g) (j:Fin n) {x:E n} (hx:x ∈ c.φ.source) :
   dz j (h_136 c.φ g) x =
     tanDz c.e j g (c.φ x)+conj (p69 r x j)*fderiv ℝ g (c.φ x) c.e:=by
 have hev:star (h_136 c.φ g) =ᶠ[𝓝 x] star (g ∘ p80 r c.e):=by
   filter_upwards [c.φ.open_source.mem_nhds hx] with z hz
   simp [h_136,hz,c.hφ_eq z hz]
 have hfd:fderiv ℝ (star (h_136 c.φ g)) x=fderiv ℝ (star (g ∘ p80 r c.e)) x:=hev.fderiv_eq
 have hd:dz j (h_136 c.φ g) x=dz j (g ∘ p80 r c.e) x:=by
   simp only [dz,Pi.star_apply,dbarCoeff,hfd]
 rw [hd,h_123 hr c.e j hg x,c.hφ_eq x hx,p88]
theorem h_179 {r:E n → ℝ} (hr:Definer Ω r) (c:ChartData Ω r)
   {η:E n → ℝ} (hη:ContDiff ℝ ∞ η) (hηcs:HasCompactSupport η) (hηsub:tsupport η ⊆ c.φ.target)
   {W₂:Set (E n)} (hW₂_sub:W₂ ⊆ c.φ.target) (hη1:∀ y ∈ W₂,η y=1)
   {um ψ:Form n} (hψ_cd:∀ M,ContDiff ℝ ∞ (ψ M)) (hψ_cs:∀ M,HasCompactSupport (ψ M))
   (hψ_sub:∀ M,tsupport (ψ M) ⊆ W₂)
   {x:E n} (hx:x ∈ c.φ.source ∩ Ω) :
   (∑ M:Idx n,(fderiv ℝ r x c.e:ℂ) *
     ((∑ J,P2 c M J*h_157 c um J (c.φ x))*fderiv ℝ (ψ M) (c.φ x) c.e +
      (∑ p:Fin (n+n),∑ J,A2 c η p M J (c.φ x)*h_157 c um J (c.φ x) *
         fderiv ℝ (ψ M) (c.φ x) (h_148 c.he p).val) +
      ∑ J,B2 c η M J (c.φ x)*h_157 c um J (c.φ x) * ψ M (c.φ x))) =
   ∑ K,∑ j:Fin n,if j ∈ K then 0 else
     orderSign K j*um (insert j K) x*dz j (fun z=>∑ M:Idx n,M2 c η K M z*h_136 c.φ (ψ M) z) x:=by
 let Φ:Form n:=fun K z=>∑ M:Idx n,M2 c η K M z*h_136 c.φ (ψ M) z
 have hψ_tgt (M:Idx n):tsupport (ψ M) ⊆ c.φ.target:=(hψ_sub M).trans hW₂_sub
 have hx_tgt:c.φ x ∈ c.φ.target ∧ ⟪c.e,c.φ x⟫_ℝ < 0:=⟨c.φ.map_source hx.1,(c.hΩ_src x hx.1).mp hx.2⟩
 have hw_eq (J:Idx n):h_157 c um J (c.φ x)=p58 (c.v x) (fun I=>um I x) J:=by
   simp [h_157,hx_tgt,c.φ.left_inv hx.1]
 have hu_rec (I:Idx n):um I x=∑ J,h_141 (c.v x) I J*h_157 c um J (c.φ x):=by
   simp_rw [hw_eq,← h_142]
   exact (congrFun (p65 (c.hgood x hx.1).1 (fun K=>um K x)) I).symm
 have hdΦ (K:Idx n) (j:Fin n):dz j (Φ K) x =
     ∑ M,(dz j (M2 c η K M) x * ψ M (c.φ x) +
       M2 c η K M x*(tanDz c.e j (ψ M) (c.φ x)+conj (p69 r x j)*fderiv ℝ (ψ M) (c.φ x) c.e)):=by
   have hdz_s:dz j (Φ K) x=∑ M,dz j (fun z=>M2 c η K M z*h_136 c.φ (ψ M) z) x:=by
     have hst:star (Φ K)=fun z=>∑ M,star (fun w=>M2 c η K M w*h_136 c.φ (ψ M) w) z:=by
       funext z; simp [Φ,Pi.star_apply]
     change conj (dbarCoeff j (star (Φ K)) x) = _
     rw [hst,h_173 _ j (fun M _=>star_smooth ((h_166 hr.smooth c hη hηcs hηsub K M).1.mul
       (h_137 c.hφ_cd (hψ_cd M) (hψ_cs M) (hψ_tgt M)))),map_sum]
     rfl
   rw [hdz_s]
   refine fSC fun M _=>?_
   rw [h_177 (h_166 hr.smooth c hη hηcs hηsub K M).1
     (h_137 c.hφ_cd (hψ_cd M) (hψ_cs M) (hψ_tgt M)) j,
     h_178 hr.smooth c (hψ_cd M) j hx.1]
   simp [h_136,hx.1]
 have hsw:(∑ K:Idx n,∑ j:Fin n,if j ∈ K then 0 else orderSign K j*um (insert j K) x*dz j (Φ K) x) =
     ∑ M:Idx n,∑ K:Idx n,∑ j:Fin n,if j ∈ K then 0 else
       orderSign K j*um (insert j K) x*(dz j (M2 c η K M) x * ψ M (c.φ x) +
         M2 c η K M x*(tanDz c.e j (ψ M) (c.φ x)+conj (p69 r x j)*fderiv ℝ (ψ M) (c.φ x) c.e)):=by
   have h1 (K:Idx n):(∑ j:Fin n,if j ∈ K then 0 else orderSign K j*um (insert j K) x*dz j (Φ K) x) =
       ∑ M:Idx n,∑ j:Fin n,if j ∈ K then 0 else
         orderSign K j*um (insert j K) x*(dz j (M2 c η K M) x * ψ M (c.φ x) +
           M2 c η K M x*(tanDz c.e j (ψ M) (c.φ x)+conj (p69 r x j)*fderiv ℝ (ψ M) (c.φ x) c.e)):=by
     rw [sum_comm]
     refine fSC fun j _=>?_
     split
     · simp
     · rw [hdΦ K j,mul_sum]
   simp_rw [h1]; exact sum_comm
 change _ = ∑ K,∑ j:Fin n,if j ∈ K then 0 else orderSign K j*um (insert j K) x*dz j (Φ K) x
 rw [hsw]
 refine fSC fun M _=>?_
 by_cases hW:c.φ x ∈ W₂
 · have hηx:η (c.φ x)=1:=hη1 _ hW
   have hM2 (K:Idx n):M2 c η K M x=(fderiv ℝ r x c.e:ℂ)*(conj (c.β x))⁻¹ * h_141 (h_118 (c.v x)) K M:=by
     simp [M2,h_136,h_132,hx.1,hx_tgt.1,c.φ.left_inv hx.1,hηx]
   have hnorm_term:(fderiv ℝ r x c.e:ℂ)*(∑ J,P2 c M J*h_157 c um J (c.φ x))*fderiv ℝ (ψ M) (c.φ x) c.e =
       ∑ K,∑ j:Fin n,if j ∈ K then 0 else
         orderSign K j*um (insert j K) x*(M2 c η K M x*(conj (p69 r x j)*fderiv ℝ (ψ M) (c.φ x) c.e)):=by
     have hPsum:(∑ J,P2 c M J*h_157 c um J (c.φ x)) =
         p53 (EuclideanSpace.single c.k 1) (fun J=>h_157 c um J (c.φ x)) M:=by
       simp only [P2,p53,sum_mul]
       rw [sum_comm]
       refine fSC fun i _=>?_
       unfold p49
       split
       · simp
       · rename_i hi
         rw [Finset.sum_eq_single (insert i M)]
         · simp
         · intro J _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
         · simp
     have hhint:p58 (c.v x) (p53 (p69 r x) (fun I=>um I x)) M =
         conj (c.β x)*p53 (EuclideanSpace.single c.k 1) (fun J=>h_157 c um J (c.φ x)) M:=by
       have h1:(fun I=>um I x)=p58 (c.v x) (fun J=>h_157 c um J (c.φ x)):=by
         funext I; rw [h_142]; exact hu_rec I
       rw [h1,c.hint x hx.1]
       have hlin:p58 (c.v x) (fun K=>conj (c.β x)*p58 (c.v x) (p53 (EuclideanSpace.single c.k 1)
           (fun J=>h_157 c um J (c.φ x))) K) M =
           conj (c.β x)*p58 (c.v x) (p58 (c.v x) (p53 (EuclideanSpace.single c.k 1)
           (fun J=>h_157 c um J (c.φ x)))) M:=by
         simp only [h_142,mul_sum]; refine fSC fun K _=>by ring
       rw [hlin,p65 (c.hgood x hx.1).1]
     have htr:=h_121 (c.v x) (p53 (p69 r x) (fun I=>um I x)) (Pi.single M 1)
     simp only [Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at htr
     have hint_K (K:Idx n):p53 (p69 r x) (fun I=>um I x) K =
         ∑ j:Fin n,if j ∈ K then 0 else orderSign K j*um (insert j K) x*conj (p69 r x j):=by
       simp only [p53,p49]
       refine fSC fun j _=>by split <;> ring
     rw [hPsum]
     have hβnz:conj (c.β x) ≠ 0 :=
       map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _) |>.mpr (c.hgood x hx.1).2.1
     calc (fderiv ℝ r x c.e:ℂ)*p53 (EuclideanSpace.single c.k 1) (fun J=>h_157 c um J (c.φ x)) M *
           fderiv ℝ (ψ M) (c.φ x) c.e
         = (fderiv ℝ r x c.e:ℂ)*(conj (c.β x))⁻¹ * (conj (c.β x)*p53 (EuclideanSpace.single c.k 1)
             (fun J=>h_157 c um J (c.φ x)) M)*fderiv ℝ (ψ M) (c.φ x) c.e:=by
             field_simp [hβnz]
       _ = (fderiv ℝ r x c.e:ℂ)*(conj (c.β x))⁻¹ *
             (∑ K,p53 (p69 r x) (fun I=>um I x) K*h_141 (h_118 (c.v x)) K M) *
             fderiv ℝ (ψ M) (c.φ x) c.e:=by rw [← hhint,htr]; rfl
       _ = ∑ K,∑ j:Fin n,if j ∈ K then 0 else orderSign K j*um (insert j K) x *
             (M2 c η K M x*(conj (p69 r x j)*fderiv ℝ (ψ M) (c.φ x) c.e)):=by
             simp_rw [hint_K,hM2,mul_sum,sum_mul,mul_sum]
             refine fSC fun K _=>?_
             rw [sum_mul]; refine fSC fun j _=>by split <;> ring
   have htan_term:(fderiv ℝ r x c.e:ℂ)*(∑ p:Fin (n+n),∑ J,
         A2 c η p M J (c.φ x)*h_157 c um J (c.φ x)*fderiv ℝ (ψ M) (c.φ x) (h_148 c.he p).val) =
       ∑ K,∑ j:Fin n,if j ∈ K then 0 else
         orderSign K j*um (insert j K) x*(M2 c η K M x*tanDz c.e j (ψ M) (c.φ x)):=by
     rw [h_149]
     simp only [A2,A2Raw,h_148,h_132,if_pos hx_tgt.1,c.φ.left_inv hx.1,hηx,
       Complex.ofReal_one,one_mul,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,id_eq]
     have hstep (c0:ℂ) (d:Fin n → ℂ) :
         (fderiv ℝ r x c.e:ℂ)*(∑ j:Fin n,∑ J,
           (c0 * ∑ K:Idx n,if j ∈ K then 0 else orderSign K j*h_141 (c.v x) (insert j K) J *
             (conj (c.β x))⁻¹ * h_141 (h_118 (c.v x)) K M)*h_157 c um J (c.φ x)*d j) =
         c0 * ∑ K:Idx n,∑ j:Fin n,if j ∈ K then 0 else
           orderSign K j*um (insert j K) x*(M2 c η K M x*d j):=by
       simp_rw [hu_rec,hM2]
       calc (fderiv ℝ r x c.e:ℂ)*(∑ j:Fin n,∑ J,
             (c0 * ∑ K:Idx n,if j ∈ K then 0 else orderSign K j*h_141 (c.v x) (insert j K) J *
               (conj (c.β x))⁻¹ * h_141 (h_118 (c.v x)) K M)*h_157 c um J (c.φ x)*d j)
           = c0 * ∑ j:Fin n,∑ J,∑ K:Idx n,if j ∈ K then 0 else
               orderSign K j*(h_141 (c.v x) (insert j K) J*h_157 c um J (c.φ x)) *
                 ((fderiv ℝ r x c.e:ℂ)*(conj (c.β x))⁻¹ * h_141 (h_118 (c.v x)) K M*d j):=by
               rw [mul_sum,mul_sum]
               refine fSC fun j _=>?_
               rw [mul_sum,mul_sum]
               refine fSC fun J _=>?_
               simp_rw [mul_sum,sum_mul,mul_sum]
               refine fSC fun K _=>by split <;> ring
         _ = c0 * ∑ K:Idx n,∑ j:Fin n,if j ∈ K then 0 else
               orderSign K j*(∑ J,h_141 (c.v x) (insert j K) J*h_157 c um J (c.φ x)) *
                 ((fderiv ℝ r x c.e:ℂ)*(conj (c.β x))⁻¹ * h_141 (h_118 (c.v x)) K M*d j):=by
               congr 1
               have hsw1 (j:Fin n):(∑ J:Idx n,∑ K:Idx n,if j ∈ K then 0 else
                   orderSign K j*(h_141 (c.v x) (insert j K) J*h_157 c um J (c.φ x)) *
                     ((fderiv ℝ r x c.e:ℂ)*(conj (c.β x))⁻¹ * h_141 (h_118 (c.v x)) K M*d j)) =
                   ∑ K:Idx n,if j ∈ K then 0 else
                     orderSign K j*(∑ J,h_141 (c.v x) (insert j K) J*h_157 c um J (c.φ x)) *
                       ((fderiv ℝ r x c.e:ℂ)*(conj (c.β x))⁻¹ * h_141 (h_118 (c.v x)) K M*d j):=by
                 rw [sum_comm]
                 refine fSC fun K _=>by
                   split
                   · simp
                   · simp_rw [mul_sum,sum_mul]
               simp_rw [hsw1]; exact sum_comm
     rw [mul_add,hstep,hstep]
     simp only [tanDz,mul_sum,← sum_add_distrib]
     refine fSC fun K _=>?_
     refine fSC fun j _=>by split <;> ring
   have hB_term:(fderiv ℝ r x c.e:ℂ)*(∑ J,B2 c η M J (c.φ x)*h_157 c um J (c.φ x) * ψ M (c.φ x)) =
       ∑ K,∑ j:Fin n,if j ∈ K then 0 else
         orderSign K j*um (insert j K) x*(dz j (M2 c η K M) x * ψ M (c.φ x)):=by
     simp only [B2,B2Raw,h_132,if_pos hx_tgt.1,c.φ.left_inv hx.1,hηx,Complex.ofReal_one,one_mul]
     have hjn:(fderiv ℝ r x c.e:ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (c.hgood x hx.1).2.2.ne'
     have hinv:(fderiv ℝ r x c.e:ℂ)*((fderiv ℝ r x c.e)⁻¹:ℝ)=1:=by
       rw [Complex.ofReal_inv]; field_simp [hjn]
     simp_rw [hu_rec]
     calc (fderiv ℝ r x c.e:ℂ)*(∑ J,((fderiv ℝ r x c.e)⁻¹:ℝ) *
           (∑ K,∑ j:Fin n,if j ∈ K then 0 else orderSign K j*h_141 (c.v x) (insert j K) J*dz j (M2 c η K M) x) *
           h_157 c um J (c.φ x) * ψ M (c.φ x))
         = ∑ J,∑ K,∑ j:Fin n,if j ∈ K then 0 else
             orderSign K j*(h_141 (c.v x) (insert j K) J*h_157 c um J (c.φ x)) *
               (dz j (M2 c η K M) x * ψ M (c.φ x)):=by
             rw [mul_sum]
             refine fSC fun J _=>?_
             have h1:(fderiv ℝ r x c.e:ℂ)*(((fderiv ℝ r x c.e)⁻¹:ℝ) *
                 (∑ K,∑ j:Fin n,if j ∈ K then 0 else orderSign K j*h_141 (c.v x) (insert j K) J*dz j (M2 c η K M) x) *
                 h_157 c um J (c.φ x) * ψ M (c.φ x)) =
                 (∑ K,∑ j:Fin n,if j ∈ K then 0 else orderSign K j*h_141 (c.v x) (insert j K) J*dz j (M2 c η K M) x) *
                 h_157 c um J (c.φ x) * ψ M (c.φ x):=by
               calc _ = ((fderiv ℝ r x c.e:ℂ)*((fderiv ℝ r x c.e)⁻¹:ℝ)) *
                     ((∑ K,∑ j:Fin n,if j ∈ K then 0 else orderSign K j*h_141 (c.v x) (insert j K) J*dz j (M2 c η K M) x) *
                     h_157 c um J (c.φ x) * ψ M (c.φ x)):=by ring
                 _ = _:=by rw [hinv]; ring
             rw [h1]; simp_rw [sum_mul]
             refine fSC fun K _=>fSC fun j _=>by split <;> ring
       _ = ∑ K,∑ j:Fin n,if j ∈ K then 0 else
             orderSign K j*(∑ J,h_141 (c.v x) (insert j K) J*h_157 c um J (c.φ x)) *
               (dz j (M2 c η K M) x * ψ M (c.φ x)):=by
             rw [sum_comm]
             refine fSC fun K _=>?_
             rw [sum_comm]
             refine fSC fun j _=>by
               split
               · simp
               · simp_rw [mul_sum,sum_mul]
   rw [mul_add,mul_add,← mul_assoc,hnorm_term,htan_term,hB_term]
   simp only [← sum_add_distrib]
   refine fSC fun K _=>fSC fun j _=>by split <;> ring
 · have h0:ψ M (c.φ x)=0:=zNT fun hm=>hW (hψ_sub M hm)
   have hd0:fderiv ℝ (ψ M) (c.φ x)=0:=fdNT fun hm=>hW (hψ_sub M hm)
   simp [h0,hd0,tanDz]
theorem h_180 {r:E n → ℝ} (hr:Definer Ω r) (c:ChartData Ω r)
   {η:E n → ℝ} (hη:ContDiff ℝ ∞ η) (hηcs:HasCompactSupport η) (hηsub:tsupport η ⊆ c.φ.target)
   {W₂:Set (E n)} (hW₂_sub:W₂ ⊆ c.φ.target) (hη1:∀ y ∈ W₂,η y=1)
   {q:ℕ} {z:formDomain Ω q} {am ψ:Form n}
   (ham_ae:∀ K,(output Ω z.val.ofLp.2.ofLp.2 K:E n → ℂ) =ᵐ[volume] am K)
   (ham_lp:∀ K,MemLp (am K) 2 volume)
   (hψ_cd:∀ M,ContDiff ℝ ∞ (ψ M)) (hψ_cs:∀ M,HasCompactSupport (ψ M))
   (hψ_sub:∀ M,tsupport (ψ M) ⊆ W₂) :
   (∑ M,∫ y:E n,h_159 c am M y * ψ M y) =
     ∑ K,∫ x in Ω,z.val.ofLp.2.ofLp.2 K x*(∑ M:Idx n,M2 c η K M x*h_136 c.φ (ψ M) x):=by
 let Φ:Form n:=fun K x=>∑ M:Idx n,M2 c η K M x*h_136 c.φ (ψ M) x
 have hψ_tgt (M:Idx n):tsupport (ψ M) ⊆ c.φ.target:=(hψ_sub M).trans hW₂_sub
 have hΦ_sub (K:Idx n):tsupport (Φ K) ⊆ c.φ.source:=by
   have hK_tot:IsCompact (⋃ M ∈ (Finset.univ:Finset (Idx n)),c.φ.symm '' tsupport (ψ M)) :=
     Finset.univ.isCompact_biUnion fun M _ =>
       (hψ_cs M).isCompact.image_of_continuousOn (c.φ.continuousOn_symm.mono (hψ_tgt M))
   refine (h_143 _ hK_tot.isClosed fun M _ =>
     tsupport_mul_subset_right.trans ((h_138 (hψ_cs M) (hψ_tgt M)).trans
       (Set.subset_iUnion₂_of_subset M (Finset.mem_univ M) subset_rfl))).trans ?_
   simp only [Set.iUnion_subset_iff]
   rintro M _ _ ⟨y,hy,rfl⟩; exact c.φ.map_target (hψ_tgt M hy)
 have hs_m:MeasurableSet (c.φ.source ∩ Ω):=c.φ.open_source.measurableSet.inter hr.openSet.measurableSet
 have ht_m:MeasurableSet (c.φ.target ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}) :=
   c.φ.open_target.measurableSet.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet
 have h1 (M:Idx n):(∫ y:E n,h_159 c am M y * ψ M y) =
     ∫ x in c.φ.source ∩ Ω,(fderiv ℝ r x c.e:ℂ) *
       ((conj (c.β x))⁻¹ * p58 (c.v x) (fun K=>am K x) M) * ψ M (c.φ x):=by
   have hsub_int:(∫ y:E n,h_159 c am M y * ψ M y) =
       ∫ y in c.φ '' (c.φ.source ∩ Ω),h_159 c am M y * ψ M y:=by
     rw [image_source_inter_Ω c,← integral_indicator ht_m]
     refine iCA (evA fun y=>?_)
     by_cases hy:y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 <;> simp [h_159,hy]
   rw [hsub_int,h_140 hr.smooth c.he c.hφ_eq (fun x hx=>(c.hgood x hx).2.2)
     inter_subset_left hs_m]
   refine sICF hs_m fun x hx=>?_
   have hxt:c.φ x ∈ c.φ.target ∧ ⟪c.e,c.φ x⟫_ℝ < 0:=⟨c.φ.map_source hx.1,(c.hΩ_src x hx.1).mp hx.2⟩
   simp only [h_159,if_pos hxt,c.φ.left_inv hx.1]; ring
 have h2 (K:Idx n):(∫ x in Ω,z.val.ofLp.2.ofLp.2 K x * Φ K x) =
     ∫ x in c.φ.source ∩ Ω,am K x * Φ K x:=by
   have hrest:(∫ x in Ω,z.val.ofLp.2.ofLp.2 K x * Φ K x)=∫ x in Ω,am K x * Φ K x:=by
     refine setIntegral_congr_ae hr.openSet.measurableSet ?_
     filter_upwards [(ae_restrict_iff' hr.openSet.measurableSet).mp
       (output_rep hr.openSet.measurableSet z.val.ofLp.2.ofLp.2 K),ham_ae K] with x h1' h2' hxΩ
     rw [← h2',h1' hxΩ]
   rw [hrest,← integral_indicator hr.openSet.measurableSet,← integral_indicator hs_m]
   refine iCA (evA fun x=>?_)
   by_cases hx:x ∈ c.φ.source ∩ Ω
   · simp [hx,hx.2]
   · by_cases hΩ:x ∈ Ω
     · have hxs:x ∉ c.φ.source:=fun h=>hx ⟨h,hΩ⟩
       have h0:Φ K x=0:=zNT fun hm=>hxs (hΦ_sub K hm)
       simp [hx,hΩ,h0]
     · simp [hx,hΩ]
 simp_rw [h1]; change _ = ∑ K,∫ x in Ω,z.val.ofLp.2.ofLp.2 K x * Φ K x; simp_rw [h2]
 have hi_am (K M:Idx n):IntegrableOn (fun x=>am K x*(M2 c η K M x*h_136 c.φ (ψ M) x))
     (c.φ.source ∩ Ω) volume :=
   (ham_lp K).integrable_mul (((h_166 hr.smooth c hη hηcs hηsub K M).1.continuous.mul
     (h_137 c.hφ_cd (hψ_cd M) (hψ_cs M) (hψ_tgt M)).continuous).memLp_of_hasCompactSupport (p:=2)
       (HasCompactSupport.mul_left (h_139 (hψ_cs M) (hψ_tgt M)))) |>.integrableOn
 have heq_M (M:Idx n):EqOn (fun x=>(fderiv ℝ r x c.e:ℂ) *
     ((conj (c.β x))⁻¹ * p58 (c.v x) (fun K=>am K x) M) * ψ M (c.φ x))
     (fun x=>∑ K:Idx n,am K x*(M2 c η K M x*h_136 c.φ (ψ M) x)) (c.φ.source ∩ Ω):=by
   intro x hx
   by_cases hW:c.φ x ∈ W₂
   · have hM2 (K:Idx n):M2 c η K M x=(fderiv ℝ r x c.e:ℂ)*(conj (c.β x))⁻¹ * h_141 (h_118 (c.v x)) K M:=by
       simp [M2,h_136,h_132,hx.1,c.φ.map_source hx.1,c.φ.left_inv hx.1,hη1 _ hW]
     have htr:=h_121 (c.v x) (fun K=>am K x) (Pi.single M 1)
     simp only [Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at htr
     simp only [h_136,if_pos hx.1,hM2]
     calc (fderiv ℝ r x c.e:ℂ)*((conj (c.β x))⁻¹ * p58 (c.v x) (fun K=>am K x) M) * ψ M (c.φ x)
         = (fderiv ℝ r x c.e:ℂ)*(conj (c.β x))⁻¹ * ψ M (c.φ x) *
             (∑ K,am K x*h_141 (h_118 (c.v x)) K M):=by rw [htr]; simp only [h_141]; ring
       _ = ∑ K,am K x*((fderiv ℝ r x c.e:ℂ)*(conj (c.β x))⁻¹ * h_141 (h_118 (c.v x)) K M * ψ M (c.φ x)):=by
             rw [mul_sum]; refine fSC fun K _=>by ring
   · have h0:ψ M (c.φ x)=0:=zNT fun hm=>hW (hψ_sub M hm)
     simp [h_136,hx.1,h0]
 rw [← integral_finsetSum _ fun M _=>IntegrableOn.congr_fun (iFS (Finset.univ:Finset (Idx n)) fun K _=>hi_am K M) (heq_M M).symm hs_m,
   ← integral_finsetSum _ fun K _=>show IntegrableOn (fun x=>am K x * Φ K x) (c.φ.source ∩ Ω) volume from
     IntegrableOn.congr_fun (iFS (Finset.univ:Finset (Idx n)) fun M _=>hi_am K M) (fun x _=>by simp only [Φ,mul_sum]) hs_m]
 refine sICF hs_m fun x hx=>?_
 simp only [Φ,mul_sum]; rw [sum_comm]
 exact fSC fun M _=>heq_M M hx
theorem h_181 {r:E n → ℝ} (hr:Definer Ω r) (c:ChartData Ω r)
   {η:E n → ℝ} (hη:ContDiff ℝ ∞ η) (hηcs:HasCompactSupport η) (hηsub:tsupport η ⊆ c.φ.target)
   {um ψ:Form n} (hw_lp:∀ J,MemLp (h_157 c um J) 2 volume)
   (hψ_cd:∀ M,ContDiff ℝ ∞ (ψ M)) (hψ_cs:∀ M,HasCompactSupport (ψ M)) :
   (∑ M,∫ y:E n,((∑ J,P2 c M J*h_157 c um J y)*fderiv ℝ (ψ M) y c.e +
     (∑ p:Fin (n+n),∑ J,A2 c η p M J y*h_157 c um J y*fderiv ℝ (ψ M) y (h_148 c.he p).val) +
     ∑ J,B2 c η M J y*h_157 c um J y * ψ M y)) =
   ∫ x in c.φ.source ∩ Ω,∑ M,(fderiv ℝ r x c.e:ℂ) *
     ((∑ J,P2 c M J*h_157 c um J (c.φ x))*fderiv ℝ (ψ M) (c.φ x) c.e +
      (∑ p:Fin (n+n),∑ J,A2 c η p M J (c.φ x)*h_157 c um J (c.φ x) *
         fderiv ℝ (ψ M) (c.φ x) (h_148 c.he p).val) +
      ∑ J,B2 c η M J (c.φ x)*h_157 c um J (c.φ x) * ψ M (c.φ x)):=by
 have hs_m:MeasurableSet (c.φ.source ∩ Ω):=c.φ.open_source.measurableSet.inter hr.openSet.measurableSet
 have ht_m:MeasurableSet (c.φ.target ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}) :=
   c.φ.open_target.measurableSet.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet
 have hlhs_change (M:Idx n) :
     (∫ y:E n,((∑ J,P2 c M J*h_157 c um J y)*fderiv ℝ (ψ M) y c.e +
       (∑ p:Fin (n+n),∑ J,A2 c η p M J y*h_157 c um J y*fderiv ℝ (ψ M) y (h_148 c.he p).val) +
       ∑ J,B2 c η M J y*h_157 c um J y * ψ M y)) =
     ∫ x in c.φ.source ∩ Ω,(fderiv ℝ r x c.e:ℂ) *
       ((∑ J,P2 c M J*h_157 c um J (c.φ x))*fderiv ℝ (ψ M) (c.φ x) c.e +
        (∑ p:Fin (n+n),∑ J,A2 c η p M J (c.φ x)*h_157 c um J (c.φ x) *
           fderiv ℝ (ψ M) (c.φ x) (h_148 c.he p).val) +
        ∑ J,B2 c η M J (c.φ x)*h_157 c um J (c.φ x) * ψ M (c.φ x)):=by
   have hsub:(∫ y:E n,((∑ J,P2 c M J*h_157 c um J y)*fderiv ℝ (ψ M) y c.e +
       (∑ p:Fin (n+n),∑ J,A2 c η p M J y*h_157 c um J y*fderiv ℝ (ψ M) y (h_148 c.he p).val) +
       ∑ J,B2 c η M J y*h_157 c um J y * ψ M y)) =
       ∫ y in c.φ '' (c.φ.source ∩ Ω),((∑ J,P2 c M J*h_157 c um J y)*fderiv ℝ (ψ M) y c.e +
       (∑ p:Fin (n+n),∑ J,A2 c η p M J y*h_157 c um J y*fderiv ℝ (ψ M) y (h_148 c.he p).val) +
       ∑ J,B2 c η M J y*h_157 c um J y * ψ M y):=by
     rw [image_source_inter_Ω c,← integral_indicator ht_m]
     refine iCA (evA fun y=>?_)
     by_cases hy:y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 <;> simp [h_157,hy]
   rw [hsub,h_140 hr.smooth c.he c.hφ_eq (fun x hx=>(c.hgood x hx).2.2)
     inter_subset_left hs_m]
 simp_rw [hlhs_change]
 have hi_tot (M:Idx n):IntegrableOn (fun x=>(fderiv ℝ r x c.e:ℂ) *
     ((∑ J,P2 c M J*h_157 c um J (c.φ x))*fderiv ℝ (ψ M) (c.φ x) c.e +
      (∑ p:Fin (n+n),∑ J,A2 c η p M J (c.φ x)*h_157 c um J (c.φ x) *
         fderiv ℝ (ψ M) (c.φ x) (h_148 c.he p).val) +
      ∑ J,B2 c η M J (c.φ x)*h_157 c um J (c.φ x) * ψ M (c.φ x))) (c.φ.source ∩ Ω) volume:=by
   have hψ_lp:MemLp (ψ M) 2 volume:=(hψ_cd M).continuous.memLp_of_hasCompactSupport (hψ_cs M)
   have hD_lp (u:E n):MemLp (fun y=>fderiv ℝ (ψ M) y u) 2 volume :=
     (((hψ_cd M).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
       ((hψ_cs M).fderiv_apply ℝ u)
   have hi_y:IntegrableOn (fun y=>(∑ J,P2 c M J*h_157 c um J y)*fderiv ℝ (ψ M) y c.e +
       (∑ p:Fin (n+n),∑ J,A2 c η p M J y*h_157 c um J y*fderiv ℝ (ψ M) y (h_148 c.he p).val) +
       ∑ J,B2 c η M J y*h_157 c um J y * ψ M y) (c.φ '' (c.φ.source ∩ Ω)) volume:=by
     refine (((memLp_finsetSum _ fun J _=>(hw_lp J).const_mul (P2 c M J)).integrable_mul (hD_lp c.e)).add
       (iFS _ fun p _=>iFS _ fun J _=>?_)).add
       (iFS _ fun J _=>?_) |>.integrableOn
     · obtain ⟨C,_,hC⟩:=h_128 (h_169 c hη hηcs hηsub p M J).1 (h_169 c hη hηcs hηsub p M J).2
       exact ((hw_lp J).of_le_mul (c:=C)
         ((h_169 c hη hηcs hηsub p M J).1.continuous.measurable.aestronglyMeasurable.mul (hw_lp J).aestronglyMeasurable)
         (evA fun y=>by dsimp only [Pi.mul_apply]; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC y) (nNN _))).integrable_mul
           (hD_lp (h_148 c.he p).val)
     · obtain ⟨C,_,hC⟩:=h_128 (h_170 hr.smooth c hη hηcs hηsub M J).1 (h_170 hr.smooth c hη hηcs hηsub M J).2
       exact ((hw_lp J).of_le_mul (c:=C)
         ((h_170 hr.smooth c hη hηcs hηsub M J).1.continuous.measurable.aestronglyMeasurable.mul (hw_lp J).aestronglyMeasurable)
         (evA fun y=>by dsimp only [Pi.mul_apply]; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC y) (nNN _))).integrable_mul hψ_lp
   have hder:∀ x ∈ c.φ.source ∩ Ω,HasFDerivWithinAt c.φ (fderiv ℝ (p80 r c.e) x) (c.φ.source ∩ Ω) x:=fun x hx=>by
     have heq:c.φ =ᶠ[𝓝 x] p80 r c.e:=by
       filter_upwards [c.φ.open_source.mem_nhds hx.1] with z hz; exact c.hφ_eq z hz
     exact ((p83 hr.smooth c.e x).congr_of_eventuallyEq heq |>.congr_fderiv
       (p83 hr.smooth c.e x).fderiv.symm).hasFDerivWithinAt
   have hchg:=(MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
     (μ:=(volume:Measure (E n))) hs_m hder (c.φ.injOn.mono inter_subset_left) _).mp hi_y
   refine hchg.congr_fun (fun x hx=>?_) hs_m
   dsimp only
   rw [h_117 hr.smooth c.he x,abs_of_pos (c.hgood x hx.1).2.2,Complex.real_smul]
 rw [← integral_finsetSum _ fun M _=>hi_tot M]
theorem h_182 {q:ℕ} {z:formDomain Ω q} {Φ:Form n}
   (hΦ_cd:∀ K,ContDiff ℝ ∞ (Φ K)) (hΦ_cs:∀ K,HasCompactSupport (Φ K)) (K:Idx n) :
   (∫ x in Ω,z.val.ofLp.2.ofLp.2 K x * Φ K x) =
     ∑ j:Fin n,if j ∈ K then 0 else
       orderSign K j * ∫ x in Ω,graphForm Ω q z (insert j K) x*dz j (Φ K) x:=by
 by_cases hK:K.card=q - 1
 · let vK:E n → ℂ:=star (Φ K)
   have hvK_cd:ContDiff ℝ ∞ vK:=star_smooth (hΦ_cd K)
   have hvK_cs:HasCompactSupport vK:=(hΦ_cs K).comp_left (g:=star) (by simp)
   have hvK_lp:MemLp vK 2 (volume.restrict Ω) :=
     hvK_cd.continuous.memLp_of_hasCompactSupport hvK_cs
   have hgr:=(smooth_grad hvK_cd hvK_cs hvK_lp.coeFn_toLp).maximal K
   rw [hK] at hgr
   have hadj:=congrArg (starRingEnd ℂ) (z.property.2.test hgr)
   rw [inner_conj_symm,inner_conj_symm,wedge_inner,axis_right] at hadj
   have h2:=congrArg (starRingEnd ℂ) hadj
   simp only [map_sum,inner_conj_symm] at h2
   change (∑ i:Fin n,⟪(test_deriv Ω hvK_cd hvK_cs i).toLp _,lower i (graphForm Ω q z) K⟫_ℂ) =
     ⟪hvK_lp.toLp vK,z.val.ofLp.2.ofLp.2 K⟫_ℂ at h2
   have hrhs_k:⟪hvK_lp.toLp vK,z.val.ofLp.2.ofLp.2 K⟫_ℂ = ∫ x in Ω,z.val.ofLp.2.ofLp.2 K x * Φ K x:=by
     rw [L2.inner_def]
     refine iCA ?_
     filter_upwards [hvK_lp.coeFn_toLp] with x hx
     rw [RCLike.inner_apply,hx]
     simp only [vK,Pi.star_apply,RCLike.star_def,starRingEnd_self_apply,mul_comm]
   rw [← hrhs_k,← h2]
   refine fSC fun j _=>?_
   rw [lower_apply]
   split
   · rw [inner_zero_right]
   · rw [L2.inner_def,← integral_const_mul]
     refine iCA ?_
     filter_upwards [(test_deriv Ω hvK_cd hvK_cs j).coeFn_toLp,
       Lp.coeFn_smul (orderSign K j) (graphForm Ω q z (insert j K))] with x h1 h2'
     rw [RCLike.inner_apply,h1,h2']
     change orderSign K j*graphForm Ω q z (insert j K) x*conj (dbarCoeff j (star (Φ K)) x) = _
     change _ = orderSign K j*(graphForm Ω q z (insert j K) x*conj (dbarCoeff j (star (Φ K)) x))
     ring
 · have hl:(∫ x in Ω,z.val.ofLp.2.ofLp.2 K x * Φ K x)=0:=by
     have ha0:z.val.ofLp.2.ofLp.2 K=0:=z.property.2.2.1 K hK
     rw [ha0]
     refine integral_eq_zero_of_ae ?_
     filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx; rw [hx]; simp
   have hr':(∑ j:Fin n,if j ∈ K then 0 else
       orderSign K j * ∫ x in Ω,graphForm Ω q z (insert j K) x*dz j (Φ K) x)=0:=by
     refine sum_eq_zero fun j _=>?_
     split
     · rfl
     · rename_i hj
       have hc:(insert j K).card ≠ q:=by
         rw [Finset.card_insert_of_notMem hj]; omega
       have hu0:graphForm Ω q z (insert j K)=0:=z.property.1.1 _ hc
       rw [hu0]
       have hi0:(∫ x in Ω,(0:ScalarL2 Ω) x*dz j (Φ K) x)=0:=by
         refine integral_eq_zero_of_ae ?_
         filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx; rw [hx]; simp
       rw [hi0,mul_zero]
   rw [hl,hr']
theorem h_183 {r:E n → ℝ} (hr:Definer Ω r) (c:ChartData Ω r)
   {q:ℕ} {z:formDomain Ω q} {um Φ:Form n}
   (hum_ae:∀ J,(output Ω (graphForm Ω q z) J:E n → ℂ) =ᵐ[volume] um J)
   (hum_lp:∀ J,MemLp (um J) 2 volume)
   (hΦ_cd:∀ K,ContDiff ℝ ∞ (Φ K)) (hΦ_cs:∀ K,HasCompactSupport (Φ K))
   (hΦ_sub:∀ K,tsupport (Φ K) ⊆ c.φ.source) :
   (∑ K,∫ x in Ω,z.val.ofLp.2.ofLp.2 K x * Φ K x) =
     ∫ x in c.φ.source ∩ Ω,∑ K,∑ j:Fin n,
       if j ∈ K then 0 else orderSign K j*um (insert j K) x*dz j (Φ K) x:=by
 have hs_m:MeasurableSet (c.φ.source ∩ Ω):=c.φ.open_source.measurableSet.inter hr.openSet.measurableSet
 simp_rw [h_182 hΦ_cd hΦ_cs]
 have hterm (K:Idx n) (j:Fin n) :
     (∫ x in Ω,graphForm Ω q z (insert j K) x*dz j (Φ K) x) =
       ∫ x in c.φ.source ∩ Ω,um (insert j K) x*dz j (Φ K) x:=by
   have h1:(∫ x in Ω,graphForm Ω q z (insert j K) x*dz j (Φ K) x) =
       ∫ x in Ω,um (insert j K) x*dz j (Φ K) x:=by
     refine setIntegral_congr_ae hr.openSet.measurableSet ?_
     filter_upwards [(ae_restrict_iff' hr.openSet.measurableSet).mp
       (output_rep hr.openSet.measurableSet (graphForm Ω q z) (insert j K)),hum_ae (insert j K)]
       with x h1' h2' hxΩ
     rw [← h2',h1' hxΩ]
   rw [h1,← integral_indicator hr.openSet.measurableSet,← integral_indicator hs_m]
   refine iCA (evA fun x=>?_)
   by_cases hx:x ∈ c.φ.source ∩ Ω
   · simp [hx,hx.2]
   · by_cases hΩ:x ∈ Ω
     · have hxs:x ∉ c.φ.source:=fun h=>hx ⟨h,hΩ⟩
       have h0:dz j (Φ K) x=0:=h_176 fun hm=>hxs (hΦ_sub K hm)
       simp [hx,hΩ,h0]
     · simp [hx,hΩ]
 have hi_u (K:Idx n) (j:Fin n):IntegrableOn (fun x =>
     if j ∈ K then 0 else orderSign K j*um (insert j K) x*dz j (Φ K) x) (c.φ.source ∩ Ω) volume:=by
   split
   · exact integrableOn_zero
   · have hdz_cd:ContDiff ℝ ∞ (dz j (Φ K)):=star_smooth (smooth_B (star_smooth (hΦ_cd K)) j)
     have hdz_cs:HasCompactSupport (dz j (Φ K)) :=
       (hΦ_cs K).isCompact.of_isClosed_subset (icT _) (closure_minimal (fun x hx=>by
         by_contra hm; exact hx (h_176 hm)) (icT _))
     have hi:=((hum_lp (insert j K)).integrable_mul (hdz_cd.continuous.memLp_of_hasCompactSupport (p:=2) hdz_cs)).const_mul (orderSign K j)
     exact hi.integrableOn.congr_fun (fun x _=>by dsimp only [Pi.mul_apply]; ring) hs_m
 have hinner (K:Idx n):(∑ j:Fin n,if j ∈ K then 0 else
     orderSign K j * ∫ x in Ω,graphForm Ω q z (insert j K) x*dz j (Φ K) x) =
     ∫ x in c.φ.source ∩ Ω,∑ j:Fin n,if j ∈ K then 0 else orderSign K j*um (insert j K) x*dz j (Φ K) x:=by
   rw [integral_finsetSum Finset.univ fun j _=>hi_u K j]
   refine fSC fun j _=>?_
   split
   · simp
   · rw [hterm K j,← integral_const_mul]
     refine sICF hs_m fun x _=>by ring
 simp_rw [hinner]
 exact (integral_finsetSum Finset.univ fun K _=>iFS Finset.univ fun j _=>hi_u K j).symm
theorem h_184 {r:E n → ℝ} (hr:Definer Ω r) (c:ChartData Ω r)
   {η:E n → ℝ} (hη:ContDiff ℝ ∞ η) (hηcs:HasCompactSupport η) (hηsub:tsupport η ⊆ c.φ.target)
   {W₂:Set (E n)} (hW₂_sub:W₂ ⊆ c.φ.target) (hη1:∀ y ∈ W₂,η y=1)
   {q:ℕ} {z:formDomain Ω q}
   {K₀:Set (E n)} (hK₀:IsCompact K₀) (hK₀_sub:K₀ ⊆ c.φ.source)
   {um am:Form n}
   (hum_ae:∀ J,(output Ω (graphForm Ω q z) J:E n → ℂ) =ᵐ[volume] um J)
   (hum_m:∀ J,Measurable (um J)) (hum_lp:∀ J,MemLp (um J) 2 volume)
   (hu_supp:∀ J,∀ᵐ x:E n,x ∉ K₀ → um J x=0)
   (ham_ae:∀ K,(output Ω z.val.ofLp.2.ofLp.2 K:E n → ℂ) =ᵐ[volume] am K)
   (ham_m:∀ K,Measurable (am K)) (ham_lp:∀ K,MemLp (am K) 2 volume)
   (ha_supp:∀ K,∀ᵐ x:E n,x ∉ K₀ → am K x=0) :
   WeakHalf c.e W₂ (P2 c) (n+n) (h_148 c.he)
     (A2 c η) (B2 c η) (h_157 c um) (h_159 c am):=by
 have hw_p:=h_171 hr c hK₀ hK₀_sub hum_m hum_lp hu_supp
 have hg_p:=h_172 hr c hK₀ hK₀_sub
   ((Complex.conjCLE.contDiff.comp_contDiffOn c.hβ_cd).inv fun x hx =>
     map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _) |>.mpr (c.hgood x hx).2.1).continuousOn
   ham_m ham_lp ha_supp
 refine ⟨hw_p.1,hw_p.2.1,hg_p.1,hg_p.2,fun ψ hψ_cd hψ_cs hψ_sub=>?_⟩
 let Φ:Form n:=fun K x=>∑ M:Idx n,M2 c η K M x*h_136 c.φ (ψ M) x
 have hψ_tgt (M:Idx n):tsupport (ψ M) ⊆ c.φ.target:=(hψ_sub M).trans hW₂_sub
 have hΦ_cd (K:Idx n):ContDiff ℝ ∞ (Φ K) :=
   ContDiff.sum fun M _=>(h_166 hr.smooth c hη hηcs hηsub K M).1.mul
     (h_137 c.hφ_cd (hψ_cd M) (hψ_cs M) (hψ_tgt M))
 have hΦ_sub (K:Idx n):tsupport (Φ K) ⊆ c.φ.source:=by
   have hK_tot:IsCompact (⋃ M ∈ (Finset.univ:Finset (Idx n)),c.φ.symm '' tsupport (ψ M)) :=
     Finset.univ.isCompact_biUnion fun M _ =>
       (hψ_cs M).isCompact.image_of_continuousOn (c.φ.continuousOn_symm.mono (hψ_tgt M))
   have hsub_K:tsupport (Φ K) ⊆ ⋃ M ∈ (Finset.univ:Finset (Idx n)),c.φ.symm '' tsupport (ψ M) :=
     h_143 _ hK_tot.isClosed fun M _ =>
       tsupport_mul_subset_right.trans ((h_138 (hψ_cs M) (hψ_tgt M)).trans
         (Set.subset_iUnion₂_of_subset M (Finset.mem_univ M) subset_rfl))
   refine hsub_K.trans ?_
   simp only [Set.iUnion_subset_iff]
   rintro M _ _ ⟨y,hy,rfl⟩; exact c.φ.map_target (hψ_tgt M hy)
 have hΦ_cs (K:Idx n):HasCompactSupport (Φ K) :=
   h_146 _ fun M _ =>
     HasCompactSupport.mul_left (h_139 (hψ_cs M) (hψ_tgt M))
 have hs_m:MeasurableSet (c.φ.source ∩ Ω):=c.φ.open_source.measurableSet.inter hr.openSet.measurableSet
 rw [h_180 hr c hη hηcs hηsub hW₂_sub hη1 ham_ae ham_lp hψ_cd hψ_cs hψ_sub,
   h_183 hr c hum_ae hum_lp hΦ_cd hΦ_cs hΦ_sub,
   h_181 hr c hη hηcs hηsub hw_p.2.1 hψ_cd hψ_cs]
 exact sICF hs_m fun x hx =>
   h_179 hr c hη hηcs hηsub hW₂_sub hη1 hψ_cd hψ_cs hψ_sub hx
theorem h_185 {e:E n} {W:Set (E n)} (hW:IsOpen W)
   {P:Idx n → Idx n → ℂ} {m:ℕ} {v:Fin m → Tan e}
   {A:Fin m → Idx n → Idx n → E n → ℂ} {B:Idx n → Idx n → E n → ℂ}
   (hA:∀ p L J,ContDiff ℝ ∞ (A p L J) ∧ HasCompactSupport (A p L J))
   (hB:∀ L J,ContDiff ℝ ∞ (B L J) ∧ HasCompactSupport (B L J))
   {w g:Form n} (hw_cd:∀ J,ContDiff ℝ ∞ (w J))
   (hw_eq:∀ J,∀ y ∈ W,w J y=w J y)
   {w':Form n} (hw'_eq:∀ J,∀ y ∈ W,w' J y=w J y)
   (hg_cont:∀ L,ContinuousOn (g L) W)
   (hwh:WeakHalf e W P m v A B w' g) (L:Idx n) {y:E n} (hy:y ∈ W) :
   g L y=-(∑ J,P L J*fderiv ℝ (w J) y e)+(∑ J,B L J y*w J y) -
     ∑ p:Fin m,∑ J,(A p L J y*fderiv ℝ (w J) y (v p).val +
       fderiv ℝ (A p L J) y (v p).val*w J y):=by
 let _:=hw_eq
 let rhs:E n → ℂ:=fun z =>
   -(∑ J,P L J*fderiv ℝ (w J) z e)+(∑ J,B L J z*w J z) -
     ∑ p:Fin m,∑ J,(A p L J z*fderiv ℝ (w J) z (v p).val +
       fderiv ℝ (A p L J) z (v p).val*w J z)
 have hrhs_cont:Continuous rhs:=by
   refine ((continuous_finsetSum _ fun J _=>continuous_const.mul
     (((hw_cd J).continuous_fderiv (by simp)).clm_apply continuous_const)).neg.add
     (continuous_finsetSum _ fun J _=>(hB L J).1.continuous.mul (hw_cd J).continuous)).sub
     (continuous_finsetSum _ fun p _=>continuous_finsetSum _ fun J _ =>
       ((hA p L J).1.continuous.mul (((hw_cd J).continuous_fderiv (by simp)).clm_apply continuous_const)).add
       ((((hA p L J).1.continuous_fderiv (by simp)).clm_apply continuous_const).mul (hw_cd J).continuous))
 have hdiff0:g L y - rhs y=0 :=
   h_150 hW ((hg_cont L).sub hrhs_cont.continuousOn)
     (fun φ hφ_cd hφ_cs hφ_sub=>?_) y hy
 · exact sub_eq_zero.mp hdiff0
 · let ψ:Form n:=fun L'=>if L'=L then φ else 0
   have hψ_cd (L':Idx n):ContDiff ℝ ∞ (ψ L'):=by
     by_cases h:L'=L
     · simp [ψ,h,hφ_cd]
     · simp only [ψ,if_neg h]; exact contDiff_const
   have hψ_cs (L':Idx n):HasCompactSupport (ψ L'):=by
     by_cases h:L'=L <;> simp [ψ,h,hφ_cs,HasCompactSupport.zero]
   have hψ_sub (L':Idx n):tsupport (ψ L') ⊆ W:=by
     by_cases h:L'=L
     · simpa [ψ,h] using hφ_sub
     · simp [ψ,h]
   have heq:=hwh.eq ψ hψ_cd hψ_cs hψ_sub
   have hzl (L':Idx n) (h:L' ≠ L):(∫ z:E n,((∑ J,P L' J*w' J z)*fderiv ℝ (ψ L') z e +
       (∑ p:Fin m,∑ J,A p L' J z*w' J z*fderiv ℝ (ψ L') z (v p).val) +
       ∑ J,B L' J z*w' J z * ψ L' z))=0:=by simp [ψ,h]
   have hzr (L':Idx n) (h:L' ≠ L):(∫ z:E n,g L' z * ψ L' z)=0:=by simp [ψ,h]
   rw [Finset.sum_eq_single L (fun L' _ h=>hzl L' h) (by simp),
     Finset.sum_eq_single L (fun L' _ h=>hzr L' h) (by simp)] at heq
   simp only [ψ,↓reduceIte] at heq
   have hrew:(∫ z:E n,((∑ J,P L J*w' J z)*fderiv ℝ φ z e +
       (∑ p:Fin m,∑ J,A p L J z*w' J z*fderiv ℝ φ z (v p).val) +
       ∑ J,B L J z*w' J z * φ z)) =
       ∫ z:E n,((∑ J,P L J*w J z)*fderiv ℝ φ z e +
       (∑ p:Fin m,∑ J,A p L J z*w J z*fderiv ℝ φ z (v p).val) +
       ∑ J,B L J z*w J z * φ z):=by
     refine iCA (evA fun z=>?_)
     by_cases hz:z ∈ W
     · simp only [hw'_eq _ z hz]
     · have h0:φ z=0:=zNT fun hm=>hz (hφ_sub hm)
       have hd0:fderiv ℝ φ z=0:=fdNT fun hm=>hz (hφ_sub hm)
       simp [h0,hd0]
   rw [hrew] at heq
   have hibp_c (f:E n → ℂ) (hf:ContDiff ℝ ∞ f) (u:E n) :
       (∫ z:E n,f z*fderiv ℝ φ z u)=-(∫ z:E n,fderiv ℝ f z u * φ z) :=
     integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
       ((((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul hφ_cd.continuous).integrable_of_hasCompactSupport
         (HasCompactSupport.mul_left hφ_cs))
       ((hf.continuous.mul ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
         (HasCompactSupport.mul_left (hφ_cs.fderiv_apply ℝ u)))
       ((hf.continuous.mul hφ_cd.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hφ_cs))
       (fun z _=>hf.differentiable (by simp) z) (fun z _=>hφ_cd.differentiable (by simp) z)
   have h1:(∫ z:E n,(∑ J,P L J*w J z)*fderiv ℝ φ z e) =
       ∫ z:E n, -(∑ J,P L J*fderiv ℝ (w J) z e) * φ z:=by
     have hi (J:Idx n):Integrable (fun z=>P L J*w J z*fderiv ℝ φ z e) volume :=
       ((continuous_const.mul (hw_cd J).continuous).mul
         ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
         (HasCompactSupport.mul_left (hφ_cs.fderiv_apply ℝ e))
     have hi2 (J:Idx n):Integrable (fun z=>P L J*fderiv ℝ (w J) z e * φ z) volume :=
       ((continuous_const.mul (((hw_cd J).continuous_fderiv (by simp)).clm_apply continuous_const)).mul
         hφ_cd.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hφ_cs)
     have hl:(∫ z:E n,(∑ J,P L J*w J z)*fderiv ℝ φ z e) =
         ∑ J,P L J * ∫ z:E n,w J z*fderiv ℝ φ z e:=by
       simp_rw [sum_mul,integral_finsetSum _ fun J _=>hi J,mul_assoc,integral_const_mul]
     have hr':(∫ z:E n, -(∑ J,P L J*fderiv ℝ (w J) z e) * φ z) =
         -(∑ J,P L J * ∫ z:E n,fderiv ℝ (w J) z e * φ z):=by
       have:(fun z => -(∑ J,P L J*fderiv ℝ (w J) z e) * φ z) =
           fun z => -(∑ J,P L J*fderiv ℝ (w J) z e * φ z):=by
         funext z; rw [neg_mul,sum_mul]
       rw [this,integral_neg,integral_finsetSum _ fun J _=>hi2 J]
       congr 1; refine fSC fun J _=>by simp_rw [mul_assoc,integral_const_mul]
     rw [hl,hr',← sum_neg_distrib]
     refine fSC fun J _=>by rw [hibp_c (w J) (hw_cd J) e,mul_neg]
   have h2:(∫ z:E n,∑ p:Fin m,∑ J,A p L J z*w J z*fderiv ℝ φ z (v p).val) =
       -(∫ z:E n,(∑ p:Fin m,∑ J,(A p L J z*fderiv ℝ (w J) z (v p).val +
         fderiv ℝ (A p L J) z (v p).val*w J z)) * φ z):=by
     have hia (p:Fin m) (J:Idx n):Integrable (fun z=>A p L J z*w J z*fderiv ℝ φ z (v p).val) volume :=
       (((hA p L J).1.continuous.mul (hw_cd J).continuous).mul
         ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
         (HasCompactSupport.mul_left (hφ_cs.fderiv_apply ℝ (v p).val))
     have hir (p:Fin m) (J:Idx n):Integrable (fun z=>(A p L J z*fderiv ℝ (w J) z (v p).val +
         fderiv ℝ (A p L J) z (v p).val*w J z) * φ z) volume :=
       ((((hA p L J).1.continuous.mul (((hw_cd J).continuous_fderiv (by simp)).clm_apply continuous_const)).add
         ((((hA p L J).1.continuous_fderiv (by simp)).clm_apply continuous_const).mul (hw_cd J).continuous)).mul
         hφ_cd.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hφ_cs)
     rw [integral_finsetSum _ fun p _=>iFS _ fun J _=>hia p J]
     simp_rw [sum_mul,integral_finsetSum _ fun p _=>iFS _ fun J _=>hir p J,
       ← sum_neg_distrib]
     refine fSC fun p _=>?_
     rw [integral_finsetSum _ fun J _=>hia p J,integral_finsetSum _ fun J _=>hir p J,
       ← sum_neg_distrib]
     refine fSC fun J _=>?_
     rw [hibp_c (fun z=>A p L J z*w J z) ((hA p L J).1.mul (hw_cd J)) (v p).val]
     congr 1; refine iCA (evA fun z=>?_)
     have hfd:=((hA p L J).1.differentiable (by simp) z).hasFDerivAt.fun_mul
       ((hw_cd J).differentiable (by simp) z).hasFDerivAt
     have hfd':=congrArg (fun T=>T (v p).val) hfd.fderiv
     simp only [FunLike.coe_add,Pi.add_apply,FunLike.coe_smul,
       Pi.smul_apply,smul_eq_mul] at hfd'
     dsimp only; rw [hfd']; ring
   have hi1:Integrable (fun z=>(∑ J,P L J*w J z)*fderiv ℝ φ z e) volume :=
     ((continuous_finsetSum _ fun J _=>continuous_const.mul (hw_cd J).continuous).mul
       ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
       (HasCompactSupport.mul_left (hφ_cs.fderiv_apply ℝ e))
   have hi2:Integrable (fun z=>∑ p:Fin m,∑ J,A p L J z*w J z*fderiv ℝ φ z (v p).val) volume :=
     iFS _ fun p _=>iFS _ fun J _ =>
       (((hA p L J).1.continuous.mul (hw_cd J).continuous).mul
         ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
         (HasCompactSupport.mul_left (hφ_cs.fderiv_apply ℝ (v p).val))
   have hi3:Integrable (fun z=>∑ J,B L J z*w J z * φ z) volume :=
     iFS _ fun J _ =>
       (((hB L J).1.continuous.mul (hw_cd J).continuous).mul
         hφ_cd.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hφ_cs)
   have hi12:Integrable (fun z=>(∑ J,P L J*w J z)*fderiv ℝ φ z e +
       ∑ p:Fin m,∑ J,A p L J z*w J z*fderiv ℝ φ z (v p).val) volume:=hi1.add hi2
   rw [integral_add hi12 hi3,integral_add hi1 hi2,h1,h2] at heq
   have hrhs_int:(∫ z:E n,rhs z * φ z) =
       (∫ z:E n, -(∑ J,P L J*fderiv ℝ (w J) z e) * φ z) +
       (∫ z:E n,∑ J,B L J z*w J z * φ z) -
       (∫ z:E n,(∑ p:Fin m,∑ J,(A p L J z*fderiv ℝ (w J) z (v p).val +
         fderiv ℝ (A p L J) z (v p).val*w J z)) * φ z):=by
     have ha1:Integrable (fun z => -(∑ J,P L J*fderiv ℝ (w J) z e) * φ z) volume :=
       ((continuous_finsetSum _ fun J _=>continuous_const.mul
         (((hw_cd J).continuous_fderiv (by simp)).clm_apply continuous_const)).neg.mul
         hφ_cd.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hφ_cs)
     have ha2:Integrable (fun z=>(∑ J,B L J z*w J z) * φ z) volume :=
       ((continuous_finsetSum _ fun J _=>(hB L J).1.continuous.mul (hw_cd J).continuous).mul
         hφ_cd.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hφ_cs)
     have ha3:Integrable (fun z=>(∑ p:Fin m,∑ J,(A p L J z*fderiv ℝ (w J) z (v p).val +
         fderiv ℝ (A p L J) z (v p).val*w J z)) * φ z) volume :=
       ((continuous_finsetSum _ fun p _=>continuous_finsetSum _ fun J _ =>
         ((hA p L J).1.continuous.mul (((hw_cd J).continuous_fderiv (by simp)).clm_apply continuous_const)).add
         ((((hA p L J).1.continuous_fderiv (by simp)).clm_apply continuous_const).mul (hw_cd J).continuous)).mul
         hφ_cd.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hφ_cs)
     have ha12:Integrable (fun z => -(∑ J,P L J*fderiv ℝ (w J) z e) * φ z +
         (∑ J,B L J z*w J z) * φ z) volume:=ha1.add ha2
     have hfun:(fun z=>rhs z * φ z)=fun z =>
         (-(∑ J,P L J*fderiv ℝ (w J) z e) * φ z+(∑ J,B L J z*w J z) * φ z) -
         (∑ p:Fin m,∑ J,(A p L J z*fderiv ℝ (w J) z (v p).val +
           fderiv ℝ (A p L J) z (v p).val*w J z)) * φ z:=by
       funext z; simp only [rhs]; ring
     rw [hfun,integral_sub ha12 ha3,integral_add ha1 ha2]
     congr 2; refine iCA (evA fun z=>by dsimp only; rw [sum_mul])
   have hg_int:Integrable (fun z=>g L z * φ z) volume :=
     (hwh.g_lp L).integrable_mul (hφ_cd.continuous.memLp_of_hasCompactSupport (p:=2) hφ_cs)
   have hrh_int:Integrable (fun z=>rhs z * φ z) volume :=
     (hrhs_cont.mul hφ_cd.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hφ_cs)
   have hsub_int:(∫ z:E n,(g L z - rhs z) * φ z)=(∫ z:E n,g L z * φ z) - ∫ z:E n,rhs z * φ z:=by
     rw [← integral_sub hg_int hrh_int]; refine iCA (evA fun z=>by ring)
   simp only [Pi.sub_apply]
   rw [hsub_int,hrhs_int,← heq]; ring
end BoundaryWeakAdj

section BoundaryHelpers
open Filter
open scoped Topology Classical
theorem h_186 (e:E n) {ε:ℝ} (hε:0 < ε) {W₀ W:Set (E n)}
   (hW:cthickening ε W₀ ⊆ W) {f:E n → ℂ} (hcs:HasCompactSupport f)
   (hsub:tsupport f ⊆ W₀ ∩ {z:E n | ⟪e,z⟫_ℝ < 0}) :
   tsupport (p91 e ε f) ⊆ W ∩ {z:E n | ⟪e,z⟫_ℝ < 0}:=by
 have h1:tsupport (p91 e ε f) ⊆ W :=
   (p95 e hε).trans ((h_125 (hsub.trans inter_subset_left)).trans hW)
 refine subset_inter h1 ?_
 by_cases hne:(tsupport f).Nonempty
 · obtain ⟨z₀,hz₀,hmax⟩:=hcs.isCompact.exists_isMaxOn hne (innerSL ℝ e).continuous.continuousOn
   have hm:⟪e,z₀⟫_ℝ < 0:=(hsub hz₀).2
   have hcl:IsClosed {y:E n | ⟪e,y⟫_ℝ ≤ ⟪e,z₀⟫_ℝ} :=
     isClosed_le (innerSL ℝ e).continuous continuous_const
   have hsub2:tsupport (p91 e ε f) ⊆ {y:E n | ⟪e,y⟫_ℝ ≤ ⟪e,z₀⟫_ℝ}:=by
     refine closure_minimal ?_ hcl
     intro y hy
     by_contra hnot
     rw [Set.mem_ofPred_eq,not_le] at hnot
     apply hy
     change ∫ t:Tan e,(moll (Tan e) ε t:ℂ)*f (y - t.val)=0
     refine integral_eq_zero_of_ae (evA fun t=>?_)
     have hnt:y - t.val ∉ tsupport f:=fun ht=>by
       have hle:⟪e,y - t.val⟫_ℝ ≤ ⟪e,z₀⟫_ℝ:=hmax ht
       have heq:⟪e,y - t.val⟫_ℝ = ⟪e,y⟫_ℝ:=by rw [inner_sub_right,p78 t,sub_zero]
       linarith
     simp [zNT hnt]
   exact hsub2.trans fun y hy=>lt_of_le_of_lt hy hm
 · rw [Set.not_nonempty_iff_eq_empty] at hne
   have hf0:f=0:=by
     funext y; exact zNT (by simp [hne])
   have ht0:p91 e ε f=0:=by
     funext y; simp [p91,p22,hf0]
   simp [ht0]
theorem h_187 (e:E n) {ε:ℝ} (hε:0 < ε)
   {K:Set (E n)} {f:E n → ℂ} (hsupp:∀ z:E n,z ∉ K → f z=0)
   {y:E n} (hy:y ∉ cthickening ε K):p91 e ε f y=0:=by
 change ∫ t:Tan e,(moll (Tan e) ε t:ℂ)*f (y - t.val)=0
 refine integral_eq_zero_of_ae (evA fun t=>?_)
 by_cases ht:t ∈ closedBall (0:Tan e) ε
 · have hnt:y - t.val ∉ K:=fun hm=>hy (by
     rw [mem_cthickening_iff]
     refine (Metric.infEDist_le_edist_of_mem hm).trans ?_
     rw [edist_dist,dist_eq_norm,sub_sub_cancel]
     have htn:‖t.val‖ ≤ ε:=by
       simpa [mem_closedBall,dist_zero_right] using ht
     exact ENNReal.ofReal_le_ofReal htn)
   simp [hsupp _ hnt]
 · have h0:moll (Tan e) ε t=0 :=
     zNT fun hm=>ht (p17 hε hm)
   simp [h0]
theorem h_188 (e:E n) {ε:ℝ} {f:E n → ℂ}
   (hneg:∀ z:E n,0 ≤ ⟪e,z⟫_ℝ → f z=0) {y:E n} (hy:0 ≤ ⟪e,y⟫_ℝ) :
   p91 e ε f y=0:=by
 change ∫ t:Tan e,(moll (Tan e) ε t:ℂ)*f (y - t.val)=0
 refine integral_eq_zero_of_ae (evA fun t=>?_)
 have hge:0 ≤ ⟪e,y - t.val⟫_ℝ:=by rw [inner_sub_right,p78 t,sub_zero]; exact hy
 simp [hneg _ hge]
theorem h_189 (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
   {q:ℕ} (hq:1 ≤ q) {χ:E n → ℝ} (hχ:ContDiff ℝ ∞ χ) (z₀:formDomain Ω q) (K:Idx n) :
   ∀ᵐ y:E n,y ∉ tsupport χ →
     output Ω (p11 ho hb hχ hq z₀).val.ofLp.2.ofLp.2 K y=0:=by
 let z:=p11 ho hb hχ hq z₀
 have hχc:ContDiff ℝ ∞ (Complex.ofRealCLM ∘ χ):=Complex.ofRealCLM.contDiff.comp hχ
 have hae:z.val.ofLp.2.ofLp.2 K =ᵐ[volume.restrict Ω] fun y =>
     (χ y:ℂ)*z₀.val.ofLp.2.ofLp.2 K y -
       ∑ i:Fin n,if i ∈ K then 0 else
         conj (dbarCoeff i (Complex.ofRealCLM ∘ χ) y)*(orderSign K i*z₀.val.ofLp.1 (insert i K) y):=by
   change (mulC ho hb hχc.continuous z₀.val.ofLp.2.ofLp.2 K -
     (∑ i:Fin n,mulC ho hb (star_smooth (smooth_B hχc i)).continuous (lower i z₀.val.ofLp.1)) K:ScalarL2 Ω)
     =ᵐ[volume.restrict Ω] _
   rw [WithLp.ofLp_sum,Finset.sum_apply]
   have hsum:=p1 Finset.univ
     (fun i:Fin n=>mulC ho hb (star_smooth (smooth_B hχc i)).continuous (lower i z₀.val.ofLp.1) K)
   have hterm:∀ i ∈ (Finset.univ:Finset (Fin n)),
       (fun y=>(mulC ho hb (star_smooth (smooth_B hχc i)).continuous (lower i z₀.val.ofLp.1) K) y)
       =ᵐ[volume.restrict Ω] fun y=>if i ∈ K then 0 else
         conj (dbarCoeff i (Complex.ofRealCLM ∘ χ) y)*(orderSign K i*z₀.val.ofLp.1 (insert i K) y):=by
     intro i _
     refine (p4 ho hb (star_smooth (smooth_B hχc i)).continuous (lower i z₀.val.ofLp.1) K).trans ?_
     rw [lower_apply]
     split
     · filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with y hy
       change conj (dbarCoeff i (Complex.ofRealCLM ∘ χ) y)*(0:ScalarL2 Ω) y=0
       rw [hy]; simp
     · filter_upwards [Lp.coeFn_smul (orderSign K i) (z₀.val.ofLp.1 (insert i K))] with y hy
       simp only [hy,Pi.smul_apply,smul_eq_mul,Pi.star_apply,RCLike.star_def]
   have hall:=(ae_ball_iff Finset.univ.countable_toSet).mpr hterm
   filter_upwards [Lp.coeFn_sub (mulC ho hb hχc.continuous z₀.val.ofLp.2.ofLp.2 K)
       (∑ i:Fin n,mulC ho hb (star_smooth (smooth_B hχc i)).continuous (lower i z₀.val.ofLp.1) K),
     p4 ho hb hχc.continuous z₀.val.ofLp.2.ofLp.2 K,hsum,hall] with y h1 h2 h3 h4
   change (mulC ho hb hχc.continuous z₀.val.ofLp.2.ofLp.2 K -
     ∑ i:Fin n,mulC ho hb (star_smooth (smooth_B hχc i)).continuous (lower i z₀.val.ofLp.1) K) y = _
   rw [h1,Pi.sub_apply,h2,h3]
   simp only [Function.comp_apply,Complex.ofRealCLM_apply]
   congr 1; exact fSC fun i hi=>h4 i hi
 have hm:=(ae_restrict_iff' ho.measurableSet).mp hae
 filter_upwards [p29 ho.measurableSet z.val.ofLp.2.ofLp.2 K,hm] with y h1 h2 hy
 rw [h1]
 by_cases hΩ:y ∈ Ω
 · rw [indicator_of_mem hΩ,h2 hΩ,zNT hy,Complex.ofReal_zero,
     zero_mul,zero_sub,neg_eq_zero]
   apply sum_eq_zero; intro i _; split
   · rfl
   · have hsub':tsupport (Complex.ofRealCLM ∘ χ) ⊆ tsupport χ:=tsupport_comp_subset rfl χ
     simp [dbarCoeff,fdNT (fun h=>hy (hsub' h))]
 · rw [indicator_of_notMem hΩ]
theorem h_190 {r:E n → ℝ} (hr:Definer Ω r) (c:ChartData Ω r)
   {K_tgt:Set (E n)} (hKt:IsCompact K_tgt) (hKt_sub:K_tgt ⊆ c.φ.target)
   {α:E n → ℂ} (hα:ContinuousOn α c.φ.source) :
   ∃ C:ℝ,0 ≤ C ∧ ∀ {S:Set (E n)},K_tgt ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0} ⊆ S →
     ∀ {f w:E n → ℂ},
       (∀ x ∈ Ω,x ∈ c.φ.source ∧ c.φ x ∈ K_tgt → ‖f x‖ ≤ ‖α x‖ * ‖w (c.φ x)‖) →
       (∀ x ∈ Ω,¬(x ∈ c.φ.source ∧ c.φ x ∈ K_tgt) → f x=0) →
       eLpNorm f 2 (volume.restrict Ω) ≤ ofReal C*eLpNorm w 2 (volume.restrict S):=by
 let K_src:Set (E n):=c.φ.symm '' K_tgt
 have hKs_comp:IsCompact K_src:=hKt.image_of_continuousOn (c.φ.continuousOn_symm.mono hKt_sub)
 have hKs_sub:K_src ⊆ c.φ.source:=by rintro _ ⟨y,hy,rfl⟩; exact c.φ.map_target (hKt_sub hy)
 have hcont:ContinuousOn (fun x=>‖α x‖ ^ 2*(fderiv ℝ r x c.e)⁻¹) K_src :=
   ((hα.mono hKs_sub).norm.pow 2).mul
     ((((hr.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.mono hKs_sub).inv₀
       fun x hx=>(c.hgood x (hKs_sub hx)).2.2.ne')
 obtain ⟨M,hM⟩:=hKs_comp.exists_bound_of_continuousOn hcont
 let M':ℝ:=max M 0
 have hM0:0 ≤ M':=le_max_right _ _
 refine ⟨√M',Real.sqrt_nonneg _,fun {S} hS {f w} hle hzero=>?_⟩
 rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
   eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
 simp only [ENNReal.toReal_ofNat]
 have hs_m:MeasurableSet (K_src ∩ Ω):=hKs_comp.isClosed.measurableSet.inter hr.openSet.measurableSet
 have himg:c.φ '' (K_src ∩ Ω)=K_tgt ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}:=by
   ext y; constructor
   · rintro ⟨x,⟨⟨y',hy',rfl⟩,hxΩ⟩,rfl⟩
     rw [c.φ.right_inv (hKt_sub hy')]
     exact ⟨hy',(c.hΩ_tgt y' (hKt_sub hy')).mp hxΩ⟩
   · rintro ⟨hyK,hyneg⟩
     refine ⟨c.φ.symm y,⟨⟨y,hyK,rfl⟩,(c.hΩ_tgt y (hKt_sub hyK)).mpr hyneg⟩,c.φ.right_inv (hKt_sub hyK)⟩
 have h1:(∫⁻ x in Ω,‖f x‖ₑ ^ (2:ℝ))=∫⁻ x in K_src ∩ Ω,‖f x‖ₑ ^ (2:ℝ):=by
   rw [← Measure.restrict_restrict hKs_comp.isClosed.measurableSet,
     ← lintegral_indicator hKs_comp.isClosed.measurableSet]
   refine setLIntegral_congr_fun hr.openSet.measurableSet fun x hxΩ=>?_
   by_cases hxK:x ∈ K_src
   · simp [hxK]
   · have hnot:¬(x ∈ c.φ.source ∧ c.φ x ∈ K_tgt):=fun ⟨h1,h2⟩ =>
       hxK ⟨c.φ x,h2,c.φ.left_inv h1⟩
     simp [hxK,hzero x hxΩ hnot]
 have h2:(∫⁻ x in K_src ∩ Ω,‖f x‖ₑ ^ (2:ℝ)) ≤
     ofReal M' * ∫⁻ y in S,‖w y‖ₑ ^ (2:ℝ):=by
   have hpt:∀ x ∈ K_src ∩ Ω,‖f x‖ₑ ^ (2:ℝ) ≤
       ofReal M'*(ofReal (fderiv ℝ r x c.e)*‖w (c.φ x)‖ₑ ^ (2:ℝ)):=by
     rintro x ⟨hxK,hxΩ⟩
     have hxs:x ∈ c.φ.source:=hKs_sub hxK
     have hφK:c.φ x ∈ K_tgt:=by rcases hxK with ⟨y,hy,rfl⟩; rwa [c.φ.right_inv (hKt_sub hy)]
     have hbd:=hle x hxΩ ⟨hxs,hφK⟩
     have hnorm:‖f x‖ₑ ^ (2:ℝ) ≤ ‖α x‖ₑ ^ (2:ℝ)*‖w (c.φ x)‖ₑ ^ (2:ℝ):=by
       rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← enorm_mul]
       exact ENNReal.rpow_le_rpow (by rw [← ofReal_norm,← ofReal_norm,norm_mul]; exact ENNReal.ofReal_le_ofReal hbd) (by norm_num)
     refine hnorm.trans ?_
     rw [← mul_assoc]
     refine mul_le_mul_of_nonneg_right ?_ bot_le
     have hpos:0 < fderiv ℝ r x c.e:=(c.hgood x hxs).2.2
     have hMle:‖α x‖ ^ 2*(fderiv ℝ r x c.e)⁻¹ ≤ M':=by
       have:=hM x hxK
       rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hpos.le))] at this
       exact this.trans (le_max_left _ _)
     have hmul:‖α x‖ ^ 2 ≤ M'*fderiv ℝ r x c.e:=by
       have:=mul_le_mul_of_nonneg_right hMle hpos.le
       rwa [mul_assoc,inv_mul_cancel₀ hpos.ne',mul_one] at this
     rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (nNN _) (by norm_num),
       ← ofReal_mul hM0]
     exact ENNReal.ofReal_le_ofReal (by simpa [Real.rpow_two] using hmul)
   calc ∫⁻ x in K_src ∩ Ω,‖f x‖ₑ ^ (2:ℝ)
       ≤ ∫⁻ x in K_src ∩ Ω,ofReal M'*(ofReal (fderiv ℝ r x c.e)*‖w (c.φ x)‖ₑ ^ (2:ℝ)) :=
         setLIntegral_mono' hs_m hpt
     _ = ofReal M' * ∫⁻ x in K_src ∩ Ω,ofReal (fderiv ℝ r x c.e)*‖w (c.φ x)‖ₑ ^ (2:ℝ) :=
         lintegral_const_mul' _ _ ofReal_ne_top
     _ = ofReal M' * ∫⁻ y in c.φ '' (K_src ∩ Ω),‖w y‖ₑ ^ (2:ℝ):=by
         rw [h_152 hr.smooth c (inter_subset_left.trans hKs_sub) hs_m]
     _ ≤ ofReal M' * ∫⁻ y in S,‖w y‖ₑ ^ (2:ℝ) :=
         mul_le_mul_of_nonneg_left (lintegral_mono_set (himg ▸ hS)) bot_le
 rw [h1]
 calc (∫⁻ x in K_src ∩ Ω,‖f x‖ₑ ^ (2:ℝ)) ^ (1 / 2:ℝ)
     ≤ (ofReal M' * ∫⁻ y in S,‖w y‖ₑ ^ (2:ℝ)) ^ (1 / 2:ℝ) :=
       ENNReal.rpow_le_rpow h2 (by norm_num)
   _ = ofReal M' ^ (1 / 2:ℝ)*(∫⁻ y in S,‖w y‖ₑ ^ (2:ℝ)) ^ (1 / 2:ℝ) :=
       ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
   _ = ofReal √M'*(∫⁻ y in S,‖w y‖ₑ ^ (2:ℝ)) ^ (1 / 2:ℝ):=by
       rw [ENNReal.ofReal_rpow_of_nonneg hM0 (by norm_num),Real.sqrt_eq_rpow]
end BoundaryHelpers

section BoundaryStepBuild
open Filter
open scoped Topology Classical
def h_191 (k:Fin n) (J:Idx n):ℝ:=if k ∈ J then 1 else -1
theorem h_192 {a b:ℝ} (ha:0 ≤ a) (hb:0 ≤ b) {K:Set (E n)} :
   cthickening a (cthickening b K) ⊆ cthickening (a+b) K:=by
 intro x hx
 rw [mem_cthickening_iff] at hx ⊢
 refine ENNReal.le_of_forall_pos_le_add fun ε hε _=>?_
 have hlt:Metric.infEDist x (cthickening b K) < ofReal a + ε :=
   lt_of_le_of_lt hx (ENNReal.lt_add_right ofReal_ne_top (ENNReal.coe_ne_zero.mpr hε.ne'))
 obtain ⟨y,hy,hxy⟩:=Metric.infEDist_lt_iff.mp hlt
 have hyK:Metric.infEDist y K ≤ ofReal b:=mem_cthickening_iff.mp hy
 calc Metric.infEDist x K ≤ edist x y+Metric.infEDist y K:=Metric.infEDist_le_edist_add_infEDist
   _ ≤ (ofReal a + ε)+ofReal b:=add_le_add hxy.le hyK
   _ = ofReal (a+b) + ε:=by rw [ofReal_add ha hb]; abel
theorem h_193 (e:E n) (shift:ℝ) {σ:ℝ} (hσ:0 < σ)
   {ι:Type} (I:Finset ι) (c0:ι → ℂ) {f:ι → E n → ℂ}
   (hf:∀ i ∈ I,MemLp (f i) 2 (volume:Measure (E n))) (y:E n) :
   (∑ i ∈ I,c0 i*h_108 e shift σ (f i) y) =
     h_108 e shift σ (fun z=>∑ i ∈ I,c0 i*f i z) y:=by
 have hi (i:ι) (hi:i ∈ I):Integrable (fun z:E n =>
     (moll (E n) σ (y - z):ℂ)*(c0 i*f i (z+shift • e))) volume:=by
   have h1:Integrable (fun z:E n=>(moll (E n) σ (y - z):ℂ)*f i (z+shift • e)) volume :=
     ((Complex.ofRealCLM.contDiff.comp ((p14 σ).comp (contDiff_const.sub contDiff_id))).continuous.memLp_of_hasCompactSupport (p:=2)
       ((isCompact_closedBall y σ).of_isClosed_subset (icT _) (closure_minimal (fun z hz=>by
         have h:=p17 hσ (subset_closure fun (hm:moll (E n) σ (y - z)=0)=>hz (by simp [hm]))
         rwa [mem_closedBall,dist_zero_right,← dist_eq_norm,dist_comm] at h) Metric.isClosed_closedBall))).integrable_mul
       ((hf i hi).comp_measurePreserving (mpAR volume (shift • e)))
   exact (h1.const_mul (c0 i)).congr (evA fun z=>by ring)
 unfold h_108 p32
 simp_rw [mul_sum]
 rw [integral_finsetSum I fun i h=>hi i h]
 refine fSC fun i _=>?_
 rw [← integral_const_mul]
 refine iCA (evA fun z=>by ring)
theorem h_194 (c:ChartData Ω r) (L J:Idx n) (h:P1 c L J ≠ 0) :
   h_191 c.k J=-1:=by
 have hnk:c.k ∉ J:=by
   intro hk
   apply h
   simp only [P1,p52,neg_eq_zero]
   refine sum_eq_zero fun i _=>?_
   by_cases hik:i=c.k
   · subst hik; simp only [p48]
     split
     · have hne:L.erase c.k ≠ J:=fun heq=>by
         have:=heq ▸ hk; exact Finset.notMem_erase c.k L this
       simp [Pi.single_eq_of_ne hne]
     · simp
   · simp [hik]
 simp [h_191,hnk]
theorem h_195 (c:ChartData Ω r) (K J:Idx n) (h:P2 c K J ≠ 0) :
   h_191 c.k J=1:=by
 have hk:c.k ∈ J:=by
   by_contra hnk
   apply h
   simp only [P2,p53]
   refine sum_eq_zero fun i _=>?_
   by_cases hik:i=c.k
   · subst hik; simp only [p49]
     split
     · simp
     · have hne:insert c.k K ≠ J:=fun heq=>hnk (heq ▸ Finset.mem_insert_self c.k K)
       simp [Pi.single_eq_of_ne hne]
   · simp [hik]
 simp [h_191,hk]
theorem h_196 {r:E n → ℝ} (hr:Definer Ω r) (hb:Bornology.IsBounded Ω)
   {q:ℕ} (hq:1 ≤ q) (c:ChartData Ω r)
   {K₁:Set (E n)} (hK₁:IsCompact K₁) {δ₀:ℝ} (hδ₀:0 < δ₀)
   (hthick:thickening (4 * δ₀) K₁ ⊆ c.φ.target)
   {η:E n → ℝ} (hη:ContDiff ℝ ∞ η) (hηcs:HasCompactSupport η)
   (hηsub:tsupport η ⊆ c.φ.target)
   (hη1:∀ y ∈ thickening (3 * δ₀) K₁,η y=1)
   {w:Form n} (hw_m:∀ J,Measurable (w J)) (hw_lp:∀ J,MemLp (w J) 2 volume)
   (hw_supp:∀ J y,y ∉ K₁ → w J y=0)
   (hw_neg:∀ J y,0 ≤ ⟪c.e,y⟫_ℝ → w J y=0)
   (hw_deg:∀ J,J.card ≠ q → w J=0)
   {ε:ℝ} (hε0:0 < ε) (hε4:ε < δ₀ / 4)
   {g₁ε g₂ε:Form n}
   (hwh1:WeakHalf c.e (thickening (2 * δ₀) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0})
     (P1 c) (n+n) (h_148 c.he) (A1 c η) (B1 c η) (fun J=>p91 c.e ε (w J)) g₁ε)
   (hwh2:WeakHalf c.e (thickening (2 * δ₀) K₁)
     (P2 c) (n+n) (h_148 c.he) (A2 c η) (B2 c η) (fun J=>p91 c.e ε (w J)) g₂ε)
   {δ:ℝ} (hδ0:0 < δ) (hδ4:δ < δ₀ / 4) :
   let wεδ:Form n:=fun J=>h_108 c.e (h_191 c.k J * δ) (δ / 4) (p91 c.e ε (w J))
   let uεδ:Form n:=fun J x=>if x ∈ c.φ.source then p58 (c.v x) (fun I=>wεδ I (c.φ x)) J else 0
   ∃ s:formDomain Ω q,s ∈ smoothSpace Ω q ∧ Smooth uεδ ∧ Rep (graphForm Ω q s) uεδ ∧
     Rep s.val.ofLp.2.ofLp.1 (fun L x=>∑ i ∈ L,orderSign L i*dbarCoeff i (uεδ (L.erase i)) x) ∧
     Rep s.val.ofLp.2.ofLp.2 (fun K x => -conj (coDiv uεδ K x)) ∧
     (∀ J,tsupport (uεδ J) ⊆ c.φ.symm '' cthickening (3 * δ₀ / 4) K₁) ∧
     (∀ L,tsupport (fun x=>∑ i ∈ L,orderSign L i*dbarCoeff i (uεδ (L.erase i)) x) ⊆
       c.φ.symm '' cthickening (3 * δ₀ / 4) K₁) ∧
     (∀ K,tsupport (fun x => -conj (coDiv uεδ K x)) ⊆
       c.φ.symm '' cthickening (3 * δ₀ / 4) K₁) ∧
     (∀ L,∀ y ∈ thickening δ₀ K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0},
       h_158 c (fun L x=>∑ i ∈ L,orderSign L i*dbarCoeff i (uεδ (L.erase i)) x) L y - g₁ε L y =
         -(h_108 c.e (-δ) (δ / 4) (h_129 c.e ε (n+n) (h_148 c.he) (A1 c η) (B1 c η) w g₁ε L) y -
             h_129 c.e ε (n+n) (h_148 c.he) (A1 c η) (B1 c η) w g₁ε L y) +
         (∑ J,B1 c η L J y*(wεδ J y - p91 c.e ε (w J) y)) -
         ∑ p:Fin (n+n),∑ J,
           (A1 c η p L J y*(h_108 c.e (h_191 c.k J * δ) (δ / 4)
               (h_100 c.e ε (h_148 c.he p) (w J)) y - h_100 c.e ε (h_148 c.he p) (w J) y) +
            fderiv ℝ (A1 c η p L J) y (h_148 c.he p).val*(wεδ J y - p91 c.e ε (w J) y))) ∧
     (∀ K,∀ y ∈ thickening δ₀ K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0},
       h_159 c (fun K x => -conj (coDiv uεδ K x)) K y - g₂ε K y =
         -(h_108 c.e δ (δ / 4) (h_129 c.e ε (n+n) (h_148 c.he) (A2 c η) (B2 c η) w g₂ε K) y -
             h_129 c.e ε (n+n) (h_148 c.he) (A2 c η) (B2 c η) w g₂ε K y) +
         (∑ J,B2 c η K J y*(wεδ J y - p91 c.e ε (w J) y)) -
         ∑ p:Fin (n+n),∑ J,
           (A2 c η p K J y*(h_108 c.e (h_191 c.k J * δ) (δ / 4)
               (h_100 c.e ε (h_148 c.he p) (w J)) y - h_100 c.e ε (h_148 c.he p) (w J) y) +
            fderiv ℝ (A2 c η p K J) y (h_148 c.he p).val*(wεδ J y - p91 c.e ε (w J) y))):=by
 intro wεδ uεδ
 have hσ:0 < δ / 4:=div_pos hδ0 (by norm_num)
 have hct_sub:cthickening (3 * δ₀ / 4) K₁ ⊆ thickening δ₀ K₁ :=
   cthickening_subset_thickening' hδ₀ (by linarith) K₁
 have hth1_sub:thickening δ₀ K₁ ⊆ thickening (3 * δ₀) K₁ :=
   thickening_mono (by linarith) K₁
 have hth3_tgt:thickening (3 * δ₀) K₁ ⊆ c.φ.target :=
   (thickening_mono (by linarith) K₁).trans hthick
 have hwεδ_cd (J:Idx n):ContDiff ℝ ∞ (wεδ J) :=
   h_109 c.e _ hσ (p93 c.e hε0 (hw_m J) (hw_lp J)).1
 have hwεδ_ts (J:Idx n):tsupport (wεδ J) ⊆ cthickening (3 * δ₀ / 4) K₁:=by
   have h1:=h_111 c.e (h_191 c.k J * δ) hσ
     (Kset:=cthickening ε K₁) (f:=p91 c.e ε (w J))
     (evA fun y hy=>h_187 c.e hε0 (hw_supp J) hy)
   have hnorm : |h_191 c.k J * δ| * ‖c.e‖ = δ:=by
     rw [c.he,mul_one,abs_mul,abs_of_pos hδ0]
     unfold h_191; split <;> simp
   rw [hnorm] at h1
   refine h1.trans ((h_192 (by linarith) hε0.le).trans ?_)
   exact cthickening_mono (by linarith) K₁
 have hwεδ_cs (J:Idx n):HasCompactSupport (wεδ J) :=
   hK₁.cthickening.of_isClosed_subset (icT _) (hwεδ_ts J)
 have hwεδ_tgt (J:Idx n):tsupport (wεδ J) ⊆ c.φ.target :=
   (hwεδ_ts J).trans (hct_sub.trans (hth1_sub.trans hth3_tgt))
 have hu_eq (J:Idx n):uεδ J=fun x =>
     ∑ I:Idx n,h_136 c.φ (h_132 η c.φ fun z=>h_141 (c.v z) J I) x*h_136 c.φ (wεδ I) x:=by
   funext x
   by_cases hxs:x ∈ c.φ.source
   · simp only [uεδ,if_pos hxs,h_142]
     refine fSC fun I _=>?_
     by_cases hW:c.φ x ∈ thickening (3 * δ₀) K₁
     · simp [h_136,h_132,hxs,hth3_tgt hW,c.φ.left_inv hxs,hη1 _ hW]
     · have h0:wεδ I (c.φ x)=0:=zNT fun hm =>
         hW (hth1_sub (hct_sub (hwεδ_ts I hm)))
       simp [h_136,hxs,h0]
   · simp [uεδ,h_136,hxs]
 have hs_u:Smooth uεδ:=fun J=>by
   rw [hu_eq J]
   refine ⟨ContDiff.sum fun I _=>(h_137 c.hφ_cd
       (h_133 hη hηsub c.hφs_cd (h_147 c.hv_cd J I))
       (h_135 hηcs c.φ _) ((h_134 η c.φ _).trans hηsub)).mul
       (h_137 c.hφ_cd (hwεδ_cd I) (hwεδ_cs I) (hwεδ_tgt I)),
     h_146 _ fun I _ =>
       HasCompactSupport.mul_left (h_139 (hwεδ_cs I) (hwεδ_tgt I))⟩
 have hu_ts (J:Idx n):tsupport (uεδ J) ⊆ c.φ.symm '' cthickening (3 * δ₀ / 4) K₁:=by
   have hcomp:IsCompact (c.φ.symm '' cthickening (3 * δ₀ / 4) K₁) :=
     hK₁.cthickening.image_of_continuousOn
       (c.φ.continuousOn_symm.mono (hct_sub.trans (hth1_sub.trans hth3_tgt)))
   rw [hu_eq J]
   refine h_143 _ hcomp.isClosed fun I _ =>
     tsupport_mul_subset_right.trans ((h_138 (hwεδ_cs I) (hwεδ_tgt I)).trans
       (Set.image_mono (hwεδ_ts I)))
 have hhom:homogeneous uεδ q:=by
   intro J hJ; funext x
   by_cases hxs:x ∈ c.φ.source
   · simp only [uεδ,if_pos hxs]
     refine p68 (c.v x) (a:=fun I=>wεδ I (c.φ x)) (fun I hI=>?_) J hJ
     have hw0:w I=0:=hw_deg I hI
     have htm0:p91 c.e ε (w I)=0:=by funext y; simp [p91,p22,hw0]
     simp [wεδ,h_108,p32,htm0]
   · simp [uεδ,hxs]
 let K₀':Set (E n):=c.φ.symm '' cthickening (3 * δ₀ / 4) K₁
 have hK₀'_comp:IsCompact K₀' :=
   hK₁.cthickening.image_of_continuousOn (c.φ.continuousOn_symm.mono (hct_sub.trans (hth1_sub.trans hth3_tgt)))
 have hK₀'_sub:K₀' ⊆ c.φ.source:=by
   rintro _ ⟨y,hy,rfl⟩; exact c.φ.map_target (hth3_tgt (hth1_sub (hct_sub hy)))
 have hnorm:NormalBound Ω r uεδ:=by
   intro K
   have hbd_K:∃ M:ℝ,0 ≤ M ∧ ∀ y:E n,‖advect (slice uεδ K) (Complex.ofRealCLM ∘ r) y‖ ≤ M:=by
     have hreg:=slice_regular hs_u K
     have hcd:ContDiff ℝ ∞ (advect (slice uεδ K) (Complex.ofRealCLM ∘ r)) :=
       ContDiff.sum fun j _=>(star_smooth (hreg j)).mul (smooth_B (Complex.ofRealCLM.contDiff.comp hr.smooth) j)
     have hcs:HasCompactSupport (advect (slice uεδ K) (Complex.ofRealCLM ∘ r)) :=
       hK₀'_comp.of_isClosed_subset (icT _) (closure_minimal (fun y hy=>by
         by_contra hnot; apply hy
         refine sum_eq_zero fun j _=>?_
         have h0:slice uεδ K j y=0:=by
           unfold slice; split
           · rfl
           · simp [zNT fun hm=>hnot (hu_ts _ hm)]
         simp [h0]) hK₀'_comp.isClosed)
     exact h_128 hcd hcs
   obtain ⟨M₀,hM₀0,hM₀⟩:=hbd_K
   refine ⟨2*M₀ / δ,by positivity,fun y hyΩ=>?_⟩
   by_cases hlt : -δ / 2 < r y
   · have h0:advect (slice uεδ K) (Complex.ofRealCLM ∘ r) y=0:=by
       have hconj:=p72 r uεδ K y
       suffices h:p53 (p69 r y) (fun J=>uεδ J y) K=0 by
         rw [h] at hconj; exact map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _) |>.mp hconj
       by_cases hys:y ∈ c.φ.source
       · have hu_y:(fun J=>uεδ J y)=p58 (c.v y) (fun I=>wεδ I (c.φ y)):=by
           funext J; simp [uεδ,hys]
         rw [hu_y,c.hint y hys]
         have hint0:p53 (EuclideanSpace.single c.k 1) (fun I=>wεδ I (c.φ y))=0:=by
           funext L; simp only [p53,Pi.zero_apply]
           refine sum_eq_zero fun j _=>?_
           by_cases hjk:j=c.k
           · subst hjk; simp only [p49]
             split
             · simp
             · have hsh:h_191 c.k (insert c.k L)=1:=by simp [h_191]
               have hinner : -δ / 2 < ⟪c.e,c.φ y⟫_ℝ:=by
                 rwa [c.hφ_eq y hys,p82 c.he]
               have hz:=h_112 (f:=p91 c.e ε (w (insert c.k L))) c.he hσ (by linarith)
                 (evA fun z hz=>h_188 c.e (hw_neg (insert c.k L)) hz) hinner
               simp only [wεδ,hsh,one_mul,hz,mul_zero]
           · simp [hjk]
         rw [hint0]
         have hr0:p58 (c.v y) 0 K=0:=by simp [h_142]
         dsimp only; rw [hr0,mul_zero]
       · have hu0:(fun J=>uεδ J y)=0:=by funext J; simp [uεδ,hys]
         rw [hu0]; simp [p53,p49]
     rw [h0,norm_zero]
     exact mul_nonneg (by positivity) (neg_nonneg.mpr ((hr.negative y).mp hyΩ).le)
   · push Not at hlt
     calc ‖advect (slice uεδ K) (Complex.ofRealCLM ∘ r) y‖ ≤ M₀:=hM₀ y
       _ = (2*M₀ / δ)*(δ / 2):=by field_simp [hδ0.ne']
       _ ≤ (2*M₀ / δ)*(-r y):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
 obtain ⟨s,hs_mem,hs_u_rep,hs_d_rep,hs_a_rep⟩:=p2 hr hb hq hs_u hhom hnorm
 let dεδ:Form n:=fun L x=>∑ i ∈ L,orderSign L i*dbarCoeff i (uεδ (L.erase i)) x
 have hd_cd (L:Idx n):ContDiff ℝ ∞ (dεδ L) :=
   ContDiff.sum fun i _=>contDiff_const.mul (smooth_B (hs_u _).1 i)
 have hd_ts (L:Idx n):tsupport (dεδ L) ⊆ K₀' :=
   h_143 _ hK₀'_comp.isClosed fun i _ =>
     tsupport_mul_subset_right.trans (closure_minimal (fun x hx=>by
       by_contra hnot; apply hx
       have hnt:x ∉ tsupport (uεδ (L.erase i)):=fun hm=>hnot (hu_ts _ hm)
       simp [dbarCoeff,fdNT hnt]) hK₀'_comp.isClosed)
 let aεδ:Form n:=fun K x => -conj (coDiv uεδ K x)
 have ha_cd (K:Idx n):ContDiff ℝ ∞ (aεδ K) :=
   (Complex.conjCLE.contDiff.comp (slice_regular hs_u K).div).neg
 have ha_ts (K:Idx n):tsupport (aεδ K) ⊆ K₀':=by
   refine closure_minimal (fun x hx=>?_) hK₀'_comp.isClosed
   by_contra hnot; apply hx
   have h0:coDiv uεδ K x=0:=by
     unfold coDiv rowDiv
     refine sum_eq_zero fun j _=>?_
     by_cases hj:j ∈ K
     · simp [slice,hj,dbarCoeff]
     · have hnt:x ∉ tsupport (star (slice uεδ K j)):=fun hm=>hnot (hu_ts (insert j K)
         (h_145 (by simpa [slice,hj] using h_144 hm)))
       simp [dbarCoeff,fdNT hnt]
   simp [aεδ,h0]
 refine ⟨s,hs_mem,hs_u,hs_u_rep,hs_d_rep,hs_a_rep,hu_ts,hd_ts,ha_ts,?_,?_⟩
 · have hd_cs (L:Idx n):HasCompactSupport (dεδ L) :=
     hK₀'_comp.of_isClosed_subset (icT _) (hd_ts L)
   let um':Form n:=fun J=>Ω.indicator (uεδ J)
   let dm':Form n:=fun L=>Ω.indicator (dεδ L)
   have hwh_s:=h_175 hr c hη hηcs hηsub hth3_tgt hη1 hK₀'_comp hK₀'_sub
     (um:=um') (dm:=dm')
     (fun J=>(p29 hr.openSet.measurableSet (graphForm Ω q s) J).trans
       (by filter_upwards [(ae_restrict_iff' hr.openSet.measurableSet).mp (hs_u_rep J)] with x hx
           by_cases hΩ:x ∈ Ω <;> simp [um',hΩ,hx]))
     (fun J=>(hs_u J).1.continuous.measurable.indicator hr.openSet.measurableSet)
     (fun J=>((hs_u J).1.continuous.memLp_of_hasCompactSupport (hs_u J).2).indicator hr.openSet.measurableSet)
     (fun J=>evA fun x hx=>by
       by_cases hΩ:x ∈ Ω
       · simp [um',hΩ,zNT fun hm=>hx (hu_ts J hm)]
       · simp [um',hΩ])
     (fun L=>(p29 hr.openSet.measurableSet s.val.ofLp.2.ofLp.1 L).trans
       (by filter_upwards [(ae_restrict_iff' hr.openSet.measurableSet).mp (hs_d_rep L)] with x hx
           by_cases hΩ:x ∈ Ω
           · simp only [dm',indicator_of_mem hΩ]; exact hx hΩ
           · simp [dm',hΩ]))
     (fun L=>(hd_cd L).continuous.measurable.indicator hr.openSet.measurableSet)
     (fun L=>((hd_cd L).continuous.memLp_of_hasCompactSupport (hd_cs L)).indicator hr.openSet.measurableSet)
     (fun L=>evA fun x hx=>by
       by_cases hΩ:x ∈ Ω
       · simp [dm',hΩ,zNT fun hm=>hx (hd_ts L hm)]
       · simp [dm',hΩ])
   have hW1_open:IsOpen (thickening (3 * δ₀) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}) :=
     isOpen_thickening.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
   have hpush_w (J:Idx n) (y:E n) (hy:y ∈ thickening (3 * δ₀) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}) :
       h_157 c um' J y=wεδ J y:=by
     have hyt:y ∈ c.φ.target:=hth3_tgt hy.1
     have hyt2:y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0:=⟨hyt,hy.2⟩
     have hΩ:c.φ.symm y ∈ Ω:=(c.hΩ_tgt y hyt).mpr hy.2
     simp only [h_157,if_pos hyt2,um',indicator_of_mem hΩ,uεδ,if_pos (c.φ.map_target hyt),
       c.φ.right_inv hyt]
     exact congrFun (p65 (c.hgood _ (c.φ.map_target hyt)).1 (fun I=>wεδ I y)) J
   have hpush_d_eq (L:Idx n) (y:E n) (hy:y ∈ thickening (3 * δ₀) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}) :
       h_158 c dm' L y=h_158 c dεδ L y:=by
     have hyt:y ∈ c.φ.target:=hth3_tgt hy.1
     simp [h_158,hyt,dm',indicator_of_mem ((c.hΩ_tgt y hyt).mpr hy.2)]
   have hpush_d_cont (L:Idx n):ContinuousOn (h_158 c dm' L)
       (thickening (3 * δ₀) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}):=by
     have hc1:ContinuousOn (fun y=>(c.β (c.φ.symm y))⁻¹ *
         ∑ I,h_141 (c.v (c.φ.symm y)) L I*dεδ I (c.φ.symm y)) c.φ.target :=
       ((c.hβ_cd.inv fun x hx=>(c.hgood x hx).2.1).continuousOn.comp c.φ.continuousOn_symm c.φ.mapsTo_symm).mul
         (continuousOn_finsetSum _ fun I _ =>
           ((h_147 c.hv_cd L I).continuousOn.comp c.φ.continuousOn_symm c.φ.mapsTo_symm).mul
             ((hd_cd I).continuous.continuousOn.comp c.φ.continuousOn_symm c.φ.mapsTo_symm))
     exact (hc1.mono (inter_subset_left.trans hth3_tgt)).congr fun y hy=>by
       have hyt:y ∈ c.φ.target:=hth3_tgt hy.1
       have hyt2:y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0:=⟨hyt,hy.2⟩
       simp only [h_158,if_pos hyt2,dm',indicator_of_mem ((c.hΩ_tgt y hyt).mpr hy.2),h_142]
   intro L y hy
   have hy3:y ∈ thickening (3 * δ₀) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}:=⟨hth1_sub hy.1,hy.2⟩
   have hpt:=h_185 hW1_open (h_167 c hη hηcs hηsub) (h_168 hr.smooth c hη hηcs hηsub)
     hwεδ_cd (fun _ _ _=>rfl) hpush_w hpush_d_cont hwh_s L hy3
   rw [hpush_d_eq L y hy3] at hpt
   have htan (p:Fin (n+n)) (J:Idx n):fderiv ℝ (wεδ J) y (h_148 c.he p).val =
       h_108 c.e (h_191 c.k J * δ) (δ / 4) (h_100 c.e ε (h_148 c.he p) (w J)) y :=
     h_114 c.e _ hε0 hσ (h_148 c.he p) (hw_m J) (hw_lp J) y
   have hP_norm:(∑ J,P1 c L J*fderiv ℝ (wεδ J) y c.e) =
       h_108 c.e (-δ) (δ / 4) (h_129 c.e ε (n+n) (h_148 c.he) (A1 c η) (B1 c η) w g₁ε L) y:=by
     have hsum_eq:(fun z=>∑ J,P1 c L J*wεδ J z) =
         h_108 c.e (-δ) (δ / 4) (fun z=>∑ J,P1 c L J*p91 c.e ε (w J) z):=by
       funext z
       have h1:(∑ J,P1 c L J*wεδ J z) =
           ∑ J,P1 c L J*h_108 c.e (-δ) (δ / 4) (p91 c.e ε (w J)) z:=by
         refine fSC fun J _=>?_
         by_cases hP:P1 c L J=0
         · simp [hP]
         · simp [wεδ,h_194 c L J hP]
       rw [h1,h_193 c.e (-δ) hσ _ _ fun J _=>(p93 c.e hε0 (hw_m J) (hw_lp J)).1]
     have hfd:fderiv ℝ (fun z=>∑ J,P1 c L J*wεδ J z) y c.e=∑ J,P1 c L J*fderiv ℝ (wεδ J) y c.e:=by
       have h:=(HasFDerivAt.fun_sum (u:=(Finset.univ:Finset (Idx n))) fun J _ =>
         ((hwεδ_cd J).differentiable (by simp) y).hasFDerivAt.const_mul (P1 c L J)).fderiv
       simpa [FunLike.coe_sum,Finset.sum_apply] using congrArg (fun T=>T c.e) h
     rw [← hfd,hsum_eq]
     have hprops:=h_130 c.e (h_167 c hη hηcs hηsub) (h_168 hr.smooth c hη hηcs hηsub)
       hε0 hw_m hw_lp hwh1 L
     refine h_115 c.e (-δ) hσ
       (memLp_finsetSum _ fun J _=>(p93 c.e hε0 (hw_m J) (hw_lp J)).1.const_mul _)
       hprops.2.2 ?_
     intro z hz
     rw [mem_closedBall] at hz
     have hdz:dist z y ≤ 5 * δ / 4:=by
       calc dist z y ≤ dist z (y+(-δ) • c.e)+dist (y+(-δ) • c.e) y:=dist_triangle _ _ _
         _ ≤ δ / 4 + δ:=add_le_add hz (by rw [dist_eq_norm,add_sub_cancel_left,norm_smul,c.he,mul_one,Real.norm_eq_abs,abs_neg,abs_of_pos hδ0])
         _ = 5 * δ / 4:=by ring
     refine ⟨?_,?_⟩
     · obtain ⟨w₀,hw₀,hyw⟩:=mem_thickening_iff.mp hy.1
       exact mem_thickening_iff.mpr ⟨w₀,hw₀,lt_of_le_of_lt (dist_triangle z y w₀) (by linarith)⟩
     · have hle:⟪c.e,z - (y+(-δ) • c.e)⟫_ℝ ≤ δ / 4:=by
         calc ⟪c.e,z - (y+(-δ) • c.e)⟫_ℝ ≤ ‖c.e‖ * ‖z - (y+(-δ) • c.e)‖ := real_inner_le_norm _ _
           _ = dist z (y+(-δ) • c.e):=by rw [c.he,one_mul,dist_eq_norm]
           _ ≤ δ / 4:=hz
       have hcalc:⟪c.e,z - (y+(-δ) • c.e)⟫_ℝ = ⟪c.e,z⟫_ℝ - ⟪c.e,y⟫_ℝ + δ:=by
         rw [inner_sub_right,inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,c.he]; ring
       have hlt0:⟪c.e,y⟫_ℝ < 0:=hy.2
       change ⟪c.e,z⟫_ℝ < 0
       linarith [hle,hcalc,hlt0,hδ0]
   rw [hpt,hP_norm]
   simp_rw [htan]
   simp only [h_129]
   simp only [mul_sub,sum_sub_distrib,sum_add_distrib]
   ring
 · have ha_cs (K:Idx n):HasCompactSupport (aεδ K) :=
     hK₀'_comp.of_isClosed_subset (icT _) (ha_ts K)
   let um':Form n:=fun J=>Ω.indicator (uεδ J)
   let am':Form n:=fun K=>Ω.indicator (aεδ K)
   have hwh_s:=h_184 hr c hη hηcs hηsub hth3_tgt hη1 hK₀'_comp hK₀'_sub
     (um:=um') (am:=am')
     (fun J=>(p29 hr.openSet.measurableSet (graphForm Ω q s) J).trans
       (by filter_upwards [(ae_restrict_iff' hr.openSet.measurableSet).mp (hs_u_rep J)] with x hx
           by_cases hΩ:x ∈ Ω <;> simp [um',hΩ,hx]))
     (fun J=>(hs_u J).1.continuous.measurable.indicator hr.openSet.measurableSet)
     (fun J=>((hs_u J).1.continuous.memLp_of_hasCompactSupport (hs_u J).2).indicator hr.openSet.measurableSet)
     (fun J=>evA fun x hx=>by
       by_cases hΩ:x ∈ Ω
       · simp [um',hΩ,zNT fun hm=>hx (hu_ts J hm)]
       · simp [um',hΩ])
     (fun K=>(p29 hr.openSet.measurableSet s.val.ofLp.2.ofLp.2 K).trans
       (by filter_upwards [(ae_restrict_iff' hr.openSet.measurableSet).mp (hs_a_rep K)] with x hx
           by_cases hΩ:x ∈ Ω
           · simp only [am',indicator_of_mem hΩ]; exact hx hΩ
           · simp [am',hΩ]))
     (fun K=>(ha_cd K).continuous.measurable.indicator hr.openSet.measurableSet)
     (fun K=>((ha_cd K).continuous.memLp_of_hasCompactSupport (ha_cs K)).indicator hr.openSet.measurableSet)
     (fun K=>evA fun x hx=>by
       by_cases hΩ:x ∈ Ω
       · simp [am',hΩ,zNT fun hm=>hx (ha_ts K hm)]
       · simp [am',hΩ])
   have hW1_open:IsOpen (thickening (3 * δ₀) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}) :=
     isOpen_thickening.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
   have hwh_s':WeakHalf c.e (thickening (3 * δ₀) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0})
       (P2 c) (n+n) (h_148 c.he) (A2 c η) (B2 c η) (h_157 c um') (h_159 c am') :=
     ⟨hwh_s.w_meas,hwh_s.w_lp,hwh_s.g_meas,hwh_s.g_lp,fun ψ h1 h2 h3 =>
       hwh_s.eq ψ h1 h2 fun L=>(h3 L).trans inter_subset_left⟩
   have hpush_w (J:Idx n) (y:E n) (hy:y ∈ thickening (3 * δ₀) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}) :
       h_157 c um' J y=wεδ J y:=by
     have hyt:y ∈ c.φ.target:=hth3_tgt hy.1
     have hyt2:y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0:=⟨hyt,hy.2⟩
     have hΩ:c.φ.symm y ∈ Ω:=(c.hΩ_tgt y hyt).mpr hy.2
     simp only [h_157,if_pos hyt2,um',indicator_of_mem hΩ,uεδ,if_pos (c.φ.map_target hyt),
       c.φ.right_inv hyt]
     exact congrFun (p65 (c.hgood _ (c.φ.map_target hyt)).1 (fun I=>wεδ I y)) J
   have hpush_a_eq (K:Idx n) (y:E n) (hy:y ∈ thickening (3 * δ₀) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}) :
       h_159 c am' K y=h_159 c aεδ K y:=by
     have hyt:y ∈ c.φ.target:=hth3_tgt hy.1
     simp [h_159,hyt,am',indicator_of_mem ((c.hΩ_tgt y hyt).mpr hy.2)]
   have hpush_a_cont (K:Idx n):ContinuousOn (h_159 c am' K)
       (thickening (3 * δ₀) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}):=by
     have hc1:ContinuousOn (fun y=>(conj (c.β (c.φ.symm y)))⁻¹ *
         ∑ I,h_141 (c.v (c.φ.symm y)) K I*aεδ I (c.φ.symm y)) c.φ.target :=
       (((Complex.conjCLE.contDiff.comp_contDiffOn c.hβ_cd).inv fun x hx =>
         map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _) |>.mpr (c.hgood x hx).2.1).continuousOn.comp
           c.φ.continuousOn_symm c.φ.mapsTo_symm).mul
         (continuousOn_finsetSum _ fun I _ =>
           ((h_147 c.hv_cd K I).continuousOn.comp c.φ.continuousOn_symm c.φ.mapsTo_symm).mul
             ((ha_cd I).continuous.continuousOn.comp c.φ.continuousOn_symm c.φ.mapsTo_symm))
     exact (hc1.mono (inter_subset_left.trans hth3_tgt)).congr fun y hy=>by
       have hyt:y ∈ c.φ.target:=hth3_tgt hy.1
       have hyt2:y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0:=⟨hyt,hy.2⟩
       simp only [h_159,if_pos hyt2,am',indicator_of_mem ((c.hΩ_tgt y hyt).mpr hy.2),h_142]
   intro K y hy
   have hy3:y ∈ thickening (3 * δ₀) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}:=⟨hth1_sub hy.1,hy.2⟩
   have hpt:=h_185 hW1_open (h_169 c hη hηcs hηsub) (h_170 hr.smooth c hη hηcs hηsub)
     hwεδ_cd (fun _ _ _=>rfl) hpush_w hpush_a_cont hwh_s' K hy3
   rw [hpush_a_eq K y hy3] at hpt
   have htan (p:Fin (n+n)) (J:Idx n):fderiv ℝ (wεδ J) y (h_148 c.he p).val =
       h_108 c.e (h_191 c.k J * δ) (δ / 4) (h_100 c.e ε (h_148 c.he p) (w J)) y :=
     h_114 c.e _ hε0 hσ (h_148 c.he p) (hw_m J) (hw_lp J) y
   have hP_norm:(∑ J,P2 c K J*fderiv ℝ (wεδ J) y c.e) =
       h_108 c.e δ (δ / 4) (h_129 c.e ε (n+n) (h_148 c.he) (A2 c η) (B2 c η) w g₂ε K) y:=by
     have hsum_eq:(fun z=>∑ J,P2 c K J*wεδ J z) =
         h_108 c.e δ (δ / 4) (fun z=>∑ J,P2 c K J*p91 c.e ε (w J) z):=by
       funext z
       have h1:(∑ J,P2 c K J*wεδ J z) =
           ∑ J,P2 c K J*h_108 c.e δ (δ / 4) (p91 c.e ε (w J)) z:=by
         refine fSC fun J _=>?_
         by_cases hP:P2 c K J=0
         · simp [hP]
         · simp [wεδ,h_195 c K J hP]
       rw [h1,h_193 c.e δ hσ _ _ fun J _=>(p93 c.e hε0 (hw_m J) (hw_lp J)).1]
     have hfd:fderiv ℝ (fun z=>∑ J,P2 c K J*wεδ J z) y c.e=∑ J,P2 c K J*fderiv ℝ (wεδ J) y c.e:=by
       have h:=(HasFDerivAt.fun_sum (u:=(Finset.univ:Finset (Idx n))) fun J _ =>
         ((hwεδ_cd J).differentiable (by simp) y).hasFDerivAt.const_mul (P2 c K J)).fderiv
       simpa [FunLike.coe_sum,Finset.sum_apply] using congrArg (fun T=>T c.e) h
     rw [← hfd,hsum_eq]
     have hprops:=h_130 c.e (h_169 c hη hηcs hηsub) (h_170 hr.smooth c hη hηcs hηsub)
       hε0 hw_m hw_lp hwh2 K
     refine h_115 c.e δ hσ
       (memLp_finsetSum _ fun J _=>(p93 c.e hε0 (hw_m J) (hw_lp J)).1.const_mul _)
       hprops.2.2 ?_
     intro z hz
     rw [mem_closedBall] at hz
     have hdz:dist z y ≤ 5 * δ / 4:=by
       calc dist z y ≤ dist z (y + δ • c.e)+dist (y + δ • c.e) y:=dist_triangle _ _ _
         _ ≤ δ / 4 + δ:=add_le_add hz (by rw [dist_eq_norm,add_sub_cancel_left,norm_smul,c.he,mul_one,Real.norm_eq_abs,abs_of_pos hδ0])
         _ = 5 * δ / 4:=by ring
     obtain ⟨w₀,hw₀,hyw⟩:=mem_thickening_iff.mp hy.1
     exact mem_thickening_iff.mpr ⟨w₀,hw₀,lt_of_le_of_lt (dist_triangle z y w₀) (by linarith)⟩
   rw [hpt,hP_norm]
   simp_rw [htan]
   simp only [h_129]
   simp only [mul_sub,sum_sub_distrib,sum_add_distrib]
   ring
end BoundaryStepBuild

section BoundaryApprox
open Filter
open scoped Topology Classical
def bErr (e:E n) (k:Fin n) (m:ℕ) (v:Fin m → Tan e)
   (A:Fin m → Idx n → Idx n → E n → ℂ) (B:Idx n → Idx n → E n → ℂ)
   (ε δ c0:ℝ) (w h:Form n) (L:Idx n) (y:E n):ℂ :=
 -(h_108 e (c0 * δ) (δ / 4) (h L) y - h L y) +
 (∑ J,B L J y*(h_108 e (h_191 k J * δ) (δ / 4) (p91 e ε (w J)) y - p91 e ε (w J) y)) -
 ∑ p:Fin m,∑ J,
   (A p L J y*(h_108 e (h_191 k J * δ) (δ / 4) (h_100 e ε (v p) (w J)) y -
       h_100 e ε (v p) (w J) y) +
    fderiv ℝ (A p L J) y (v p).val*(h_108 e (h_191 k J * δ) (δ / 4) (p91 e ε (w J)) y -
       p91 e ε (w J) y))
theorem h_197 (e:E n) (c0:ℝ) {f:E n → ℂ}
   (hfm:Measurable f) (hf:MemLp f 2 (volume:Measure (E n))) :
   Tendsto (fun δ:ℝ=>(eLpNorm (fun y=>h_108 e (c0 * δ) (δ / 4) f y - f y) 2
     (volume:Measure (E n))).toReal) (𝓝[>] 0) (𝓝 0):=by
 simpa [Function.comp_def] using
   (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (h_116 e c0 hfm hf)
theorem h_198 (e:E n) (k:Fin n) (m:ℕ) (v:Fin m → Tan e)
   (A:Fin m → Idx n → Idx n → E n → ℂ) (B:Idx n → Idx n → E n → ℂ)
   (hA:∀ p L J,ContDiff ℝ ∞ (A p L J) ∧ HasCompactSupport (A p L J))
   (hB:∀ L J,ContDiff ℝ ∞ (B L J) ∧ HasCompactSupport (B L J))
   {ε:ℝ} (hε:0 < ε) (c0:ℝ)
   {w h:Form n} (hw_m:∀ J,Measurable (w J)) (hw_lp:∀ J,MemLp (w J) 2 volume)
   (hh_m:∀ L,Measurable (h L)) (hh_lp:∀ L,MemLp (h L) 2 volume) (L:Idx n) :
   Tendsto (fun δ:ℝ=>eLpNorm (bErr e k m v A B ε δ c0 w h L) 2 (volume:Measure (E n)))
     (𝓝[>] 0) (𝓝 0):=by
 have hCB (J:Idx n):=h_128 (hB L J).1 (hB L J).2
 choose CB hCB0 hCB_bd using hCB
 have hCA (p:Fin m) (J:Idx n):=h_128 (hA p L J).1 (hA p L J).2
 choose CA hCA0 hCA_bd using hCA
 have hdCA (p:Fin m) (J:Idx n) :=
   h_128 (((hA p L J).1.fderiv_right (by simp)).clm_apply contDiff_const)
     ((hA p L J).2.fderiv_apply ℝ (v p).val)
 choose dCA hdCA0 hdCA_bd using hdCA
 have hwε_m (J:Idx n):Measurable (p91 e ε (w J)):=by
   have hj:StronglyMeasurable (fun p:E n × Tan e=>(moll (Tan e) ε p.2:ℂ)*w J (p.1 - p.2.val)) :=
     ((Complex.continuous_ofReal.measurable.comp ((p14 ε).continuous.measurable.comp measurable_snd)).mul
       ((hw_m J).comp (measurable_fst.sub ((p90 e).continuous.measurable.comp measurable_snd)))).stronglyMeasurable
   exact hj.integral_prod_right.measurable
 have hwε_lp (J:Idx n):MemLp (p91 e ε (w J)) 2 volume:=(p93 e hε (hw_m J) (hw_lp J)).1
 have hd_m (p:Fin m) (J:Idx n):Measurable (h_100 e ε (v p) (w J)) :=
   h_127 e (v p) (hw_m J)
 have hd_lp (p:Fin m) (J:Idx n):MemLp (h_100 e ε (v p) (w J)) 2 volume :=
   h_101 e hε (v p) (hw_m J) (hw_lp J)
 let U:ℝ → ENNReal:=fun δ =>
   eLpNorm (fun y=>h_108 e (c0 * δ) (δ / 4) (h L) y - h L y) 2 volume +
   (∑ J,ofReal (CB J)*eLpNorm (fun y=>h_108 e (h_191 k J * δ) (δ / 4) (p91 e ε (w J)) y - p91 e ε (w J) y) 2 volume) +
   ∑ p:Fin m,∑ J,
     (ofReal (CA p J)*eLpNorm (fun y=>h_108 e (h_191 k J * δ) (δ / 4) (h_100 e ε (v p) (w J)) y - h_100 e ε (v p) (w J) y) 2 volume +
      ofReal (dCA p J)*eLpNorm (fun y=>h_108 e (h_191 k J * δ) (δ / 4) (p91 e ε (w J)) y - p91 e ε (w J) y) 2 volume)
 have hU_tend:Tendsto U (𝓝[>] 0) (𝓝 0):=by
   have ht0:=h_116 e c0 (hh_m L) (hh_lp L)
   have ht1:Tendsto (fun δ=>∑ J,ofReal (CB J)*eLpNorm (fun y=>h_108 e (h_191 k J * δ) (δ / 4) (p91 e ε (w J)) y - p91 e ε (w J) y) 2 volume) (𝓝[>] 0) (𝓝 0):=by
     convert tendsto_finsetSum (Finset.univ:Finset (Idx n)) fun J _ =>
       ENNReal.Tendsto.const_mul (h_116 e (h_191 k J) (hwε_m J) (hwε_lp J)) (Or.inr ofReal_ne_top)
     simp
   have ht2:Tendsto (fun δ=>∑ p:Fin m,∑ J,
       (ofReal (CA p J)*eLpNorm (fun y=>h_108 e (h_191 k J * δ) (δ / 4) (h_100 e ε (v p) (w J)) y - h_100 e ε (v p) (w J) y) 2 volume +
        ofReal (dCA p J)*eLpNorm (fun y=>h_108 e (h_191 k J * δ) (δ / 4) (p91 e ε (w J)) y - p91 e ε (w J) y) 2 volume)) (𝓝[>] 0) (𝓝 0):=by
     convert tendsto_finsetSum (Finset.univ:Finset (Fin m)) fun p _ =>
       tendsto_finsetSum (Finset.univ:Finset (Idx n)) fun J _ =>
         (ENNReal.Tendsto.const_mul (h_116 e (h_191 k J) (hd_m p J) (hd_lp p J)) (Or.inr ofReal_ne_top)).add
         (ENNReal.Tendsto.const_mul (h_116 e (h_191 k J) (hwε_m J) (hwε_lp J)) (Or.inr ofReal_ne_top))
     simp
   simpa [U] using (ht0.add ht1).add ht2
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_tend
   (evA fun _=>bot_le) ?_
 filter_upwards [self_mem_nhdsWithin] with δ hδ
 have hσ:0 < δ / 4:=div_pos hδ (by norm_num)
 have h1_lp:MemLp (fun y=>h_108 e (c0 * δ) (δ / 4) (h L) y - h L y) 2 volume :=
   ((h_110 e _ hσ (hh_m L) (hh_lp L)).1).sub (hh_lp L)
 have hdw_lp (J:Idx n):MemLp (fun y=>h_108 e (h_191 k J * δ) (δ / 4) (p91 e ε (w J)) y - p91 e ε (w J) y) 2 volume :=
   ((h_110 e _ hσ (hwε_m J) (hwε_lp J)).1).sub (hwε_lp J)
 have hdd_lp (p:Fin m) (J:Idx n):MemLp (fun y=>h_108 e (h_191 k J * δ) (δ / 4) (h_100 e ε (v p) (w J)) y - h_100 e ε (v p) (w J) y) 2 volume :=
   ((h_110 e _ hσ (hd_m p J) (hd_lp p J)).1).sub (hd_lp p J)
 have hmul_le {M:ℝ} (hM0:0 ≤ M) {a b:E n → ℂ} (ha:∀ y,‖a y‖ ≤ M) :
     eLpNorm (fun y=>a y*b y) 2 volume ≤ ofReal M*eLpNorm b 2 volume:=by
   have hle:eLpNorm (fun y=>a y*b y) 2 volume ≤ eLpNorm (M • fun y=>‖b y‖) 2 volume :=
     eLpNorm_mono_real fun y=>by rw [Pi.smul_apply,smul_eq_mul,norm_mul]; exact mul_le_mul_of_nonneg_right (ha y) (nNN _)
   refine hle.trans_eq ?_
   rw [eLpNorm_const_smul,eLpNorm_norm,show ‖M‖ₑ = ofReal M by rw [← ofReal_norm,Real.norm_of_nonneg hM0]]
 have hB_lp (J:Idx n):MemLp (fun y=>B L J y*(h_108 e (h_191 k J * δ) (δ / 4) (p91 e ε (w J)) y - p91 e ε (w J) y)) 2 volume :=
   (hdw_lp J).of_le_mul (c:=CB J) ((hB L J).1.continuous.measurable.aestronglyMeasurable.mul (hdw_lp J).aestronglyMeasurable)
     (evA fun y=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCB_bd J y) (nNN _))
 have hA1_lp (p:Fin m) (J:Idx n):MemLp (fun y=>A p L J y*(h_108 e (h_191 k J * δ) (δ / 4) (h_100 e ε (v p) (w J)) y - h_100 e ε (v p) (w J) y)) 2 volume :=
   (hdd_lp p J).of_le_mul (c:=CA p J) ((hA p L J).1.continuous.measurable.aestronglyMeasurable.mul (hdd_lp p J).aestronglyMeasurable)
     (evA fun y=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCA_bd p J y) (nNN _))
 have hA2_lp (p:Fin m) (J:Idx n):MemLp (fun y=>fderiv ℝ (A p L J) y (v p).val*(h_108 e (h_191 k J * δ) (δ / 4) (p91 e ε (w J)) y - p91 e ε (w J) y)) 2 volume :=
   (hdw_lp J).of_le_mul (c:=dCA p J) ((((hA p L J).1.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.aestronglyMeasurable.mul (hdw_lp J).aestronglyMeasurable)
     (evA fun y=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hdCA_bd p J y) (nNN _))
 have hsmB:AEStronglyMeasurable (fun y=>∑ J,B L J y*(h_108 e (h_191 k J * δ) (δ / 4) (p91 e ε (w J)) y - p91 e ε (w J) y)) volume :=
   Finset.aestronglyMeasurable_fun_sum _ fun J _=>(hB_lp J).aestronglyMeasurable
 have hsmA:AEStronglyMeasurable (fun y=>∑ p:Fin m,∑ J,(A p L J y*(h_108 e (h_191 k J * δ) (δ / 4) (h_100 e ε (v p) (w J)) y - h_100 e ε (v p) (w J) y) +
     fderiv ℝ (A p L J) y (v p).val*(h_108 e (h_191 k J * δ) (δ / 4) (p91 e ε (w J)) y - p91 e ε (w J) y))) volume :=
   Finset.aestronglyMeasurable_fun_sum _ fun p _=>Finset.aestronglyMeasurable_fun_sum _ fun J _ =>
     ((hA1_lp p J).add (hA2_lp p J)).aestronglyMeasurable
 refine (eLpNorm_sub_le (h1_lp.neg.aestronglyMeasurable.add hsmB) hsmA (by norm_num)).trans ?_
 refine add_le_add ((eLpNorm_add_le h1_lp.neg.aestronglyMeasurable hsmB (by norm_num)).trans (add_le_add ?_ ?_)) ?_
 · exact le_of_eq (eLpNorm_neg _ _ _)
 · exact (h_124 volume _ _ fun J _=>(hB_lp J).aestronglyMeasurable).trans
     (sum_le_sum fun J _=>hmul_le (hCB0 J) (hCB_bd J))
 · refine (h_124 volume _ _ fun p _=>Finset.aestronglyMeasurable_fun_sum _ fun J _ =>
     ((hA1_lp p J).add (hA2_lp p J)).aestronglyMeasurable).trans (sum_le_sum fun p _=>?_)
   refine (h_124 volume _ _ fun J _=>((hA1_lp p J).add (hA2_lp p J)).aestronglyMeasurable).trans
     (sum_le_sum fun J _=>(eLpNorm_add_le (hA1_lp p J).aestronglyMeasurable (hA2_lp p J).aestronglyMeasurable (by norm_num)).trans
       (add_le_add (hmul_le (hCA0 p J) (hCA_bd p J)) (hmul_le (hdCA0 p J) (hdCA_bd p J))))
theorem h_199 {r:E n → ℝ} (c:ChartData Ω r)
   {K_tgt S:Set (E n)} (hKt:IsCompact K_tgt) (hKt_sub:K_tgt ⊆ c.φ.target)
   {f wf:Form n} {α:Idx n → Idx n → E n → ℂ} {Cf:Idx n → Idx n → ℝ}
   (hCf0:∀ J I,0 ≤ Cf J I)
   (hCf:∀ J I,∀ {a b:E n → ℂ},
     (∀ x ∈ Ω,x ∈ c.φ.source ∧ c.φ x ∈ K_tgt → ‖a x‖ ≤ ‖α J I x‖ * ‖b (c.φ x)‖) →
     (∀ x ∈ Ω,¬(x ∈ c.φ.source ∧ c.φ x ∈ K_tgt) → a x=0) →
     eLpNorm a 2 (volume.restrict Ω) ≤ ofReal (Cf J I)*eLpNorm b 2 (volume.restrict S))
   (hα_c:∀ J I,ContinuousOn (α J I) c.φ.source)
   (hwf_m:∀ I,Measurable (wf I))
   (hrep_f:∀ J,∀ᵐ x ∂volume.restrict Ω,
     f J x=∑ I,if x ∈ c.φ.source ∧ c.φ x ∈ K_tgt then α J I x*wf I (c.φ x) else 0)
   (hwf_fin:∀ I,eLpNorm (wf I) 2 (volume.restrict S) ≠ ⊤) (J:Idx n) :
   (eLpNorm (f J) 2 (volume.restrict Ω)).toReal ≤
     ∑ I:Idx n,Cf J I*(eLpNorm (wf I) 2 (volume.restrict S)).toReal:=by
 have hKsrc_eq:{x:E n | x ∈ c.φ.source ∧ c.φ x ∈ K_tgt}=c.φ.symm '' K_tgt:=by
   ext x; constructor
   · rintro ⟨h1,h2⟩; exact ⟨c.φ x,h2,c.φ.left_inv h1⟩
   · rintro ⟨y,hy,rfl⟩; exact ⟨c.φ.map_target (hKt_sub hy),by rwa [c.φ.right_inv (hKt_sub hy)]⟩
 have hKsrc_comp:IsCompact (c.φ.symm '' K_tgt) :=
   hKt.image_of_continuousOn (c.φ.continuousOn_symm.mono hKt_sub)
 have hmeas_a (I:Idx n):AEStronglyMeasurable
     (fun x=>if x ∈ c.φ.source ∧ c.φ x ∈ K_tgt then α J I x*wf I (c.φ x) else 0) (volume.restrict Ω):=by
   have hφ_m:Measurable (fun x:E n=>if x ∈ c.φ.source then c.φ x else 0) :=
     h_154 c.φ.open_source c.φ.continuousOn_toFun
   have hα_m:Measurable (fun x:E n=>if x ∈ c.φ.source then α J I x else 0) :=
     h_154 c.φ.open_source (hα_c J I)
   have heq:(fun x=>if x ∈ c.φ.source ∧ c.φ x ∈ K_tgt then α J I x*wf I (c.φ x) else 0) =
       (c.φ.symm '' K_tgt).indicator (fun x=>(if x ∈ c.φ.source then α J I x else 0)*wf I (if x ∈ c.φ.source then c.φ x else 0)):=by
     funext x; rw [← hKsrc_eq]; by_cases hx:x ∈ c.φ.source ∧ c.φ x ∈ K_tgt <;> simp [hx]
   rw [heq]
   exact ((hα_m.mul ((hwf_m I).comp hφ_m)).indicator hKsrc_comp.isClosed.measurableSet).aestronglyMeasurable
 have h1:eLpNorm (f J) 2 (volume.restrict Ω) ≤
     ∑ I:Idx n,ofReal (Cf J I)*eLpNorm (wf I) 2 (volume.restrict S):=by
   rw [eLpNorm_congr_ae (hrep_f J)]
   refine (h_124 (volume.restrict Ω) _ _ fun I _=>hmeas_a I).trans
     (sum_le_sum fun I _=>hCf J I
       (fun x _ hx=>by simp [hx]) (fun x _ hx=>by simp [hx]))
 have hfin:(∑ I:Idx n,ofReal (Cf J I)*eLpNorm (wf I) 2 (volume.restrict S)) ≠ ⊤ :=
   ENNReal.sum_ne_top.mpr fun I _=>ENNReal.mul_ne_top ofReal_ne_top (hwf_fin I)
 have hr':=toReal_mono hfin h1
 rw [ENNReal.toReal_sum (fun I _=>ENNReal.mul_ne_top ofReal_ne_top (hwf_fin I))] at hr'
 refine hr'.trans_eq (fSC fun I _=>by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hCf0 J I)])
theorem h_200 {r:E n → ℝ} (hr:Definer Ω r) (c:ChartData Ω r)
   {K_tgt S1:Set (E n)} (hKt:IsCompact K_tgt) (hKt_sub:K_tgt ⊆ c.φ.target)
   (hS1_open:IsOpen S1)
   {βf:E n → ℂ} (hβ_c:ContinuousOn βf c.φ.source) (hβ_nz:∀ x ∈ c.φ.source,βf x ≠ 0)
   {f gε err:Form n} (hf_cd:∀ L,ContDiff ℝ ∞ (f L))
   (hf_ts:∀ L,tsupport (f L) ⊆ c.φ.symm '' K_tgt)
   (hg_m:∀ M,Measurable (gε M)) (hg_lp:∀ M,MemLp (gε M) 2 volume)
   (hdiff:∀ M,∀ y ∈ S1,(if y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 then
       (βf (c.φ.symm y))⁻¹ * p58 (c.v (c.φ.symm y)) (fun I=>f I (c.φ.symm y)) M else 0) - gε M y=err M y)
   (herr:∀ M,eLpNorm (err M) 2 volume < ofReal 1)
   {Cf:Idx n → Idx n → ℝ} (hCf0:∀ L M,0 ≤ Cf L M)
   (hCf:∀ L M,∀ {a b:E n → ℂ},
     (∀ x ∈ Ω,x ∈ c.φ.source ∧ c.φ x ∈ K_tgt → ‖a x‖ ≤ ‖βf x*h_141 (c.v x) L M‖ * ‖b (c.φ x)‖) →
     (∀ x ∈ Ω,¬(x ∈ c.φ.source ∧ c.φ x ∈ K_tgt) → a x=0) →
     eLpNorm a 2 (volume.restrict Ω) ≤ ofReal (Cf L M)*eLpNorm b 2 (volume.restrict S1))
   {BM:Idx n → ℝ} (hBM:∀ M,(eLpNorm (gε M) 2 volume).toReal+1 ≤ BM M)
   (hBM0:∀ M,0 ≤ BM M) (L:Idx n) :
   (eLpNorm (f L) 2 (volume.restrict Ω)).toReal ≤
     (∑ L':Idx n,∑ M:Idx n,Cf L' M) * ∑ M:Idx n,BM M:=by
 let wf:Form n:=fun M y=>if y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0 then
   (βf (c.φ.symm y))⁻¹ * p58 (c.v (c.φ.symm y)) (fun I=>f I (c.φ.symm y)) M else 0
 have hKsrc_comp:IsCompact (c.φ.symm '' K_tgt):=hKt.image_of_continuousOn (c.φ.continuousOn_symm.mono hKt_sub)
 have hKsrc_sub:c.φ.symm '' K_tgt ⊆ c.φ.source:=by rintro _ ⟨y,hy,rfl⟩; exact c.φ.map_target (hKt_sub hy)
 have hwf_m (M:Idx n):Measurable (wf M) :=
   (h_172 hr c hKsrc_comp hKsrc_sub (hβ_c.inv₀ hβ_nz)
     (fun I=>(hf_cd I).continuous.measurable)
     (fun I=>(hf_cd I).continuous.memLp_of_hasCompactSupport (hf_cd I |> fun _=>hKsrc_comp.of_isClosed_subset (icT _) (hf_ts I)))
     (fun I=>evA fun x hx=>zNT fun hm=>hx (hf_ts I hm))).1 M
 have htri (M:Idx n):eLpNorm (wf M) 2 (volume.restrict S1) ≤ eLpNorm (gε M) 2 volume+ofReal 1:=by
   have hae:(fun y=>wf M y - gε M y) =ᵐ[volume.restrict S1] err M:=by
     filter_upwards [ae_restrict_mem hS1_open.measurableSet] with y hy; exact hdiff M y hy
   have hdl:eLpNorm (fun y=>wf M y - gε M y) 2 (volume.restrict S1) ≤ ofReal 1:=by
     rw [eLpNorm_congr_ae hae]; exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (herr M).le
   have heq:wf M=(fun y=>wf M y - gε M y)+gε M:=by funext y; simp
   rw [heq]
   refine (eLpNorm_add_le ((hwf_m M).aestronglyMeasurable.restrict.sub (hg_m M).aestronglyMeasurable.restrict)
     (hg_m M).aestronglyMeasurable.restrict (by norm_num)).trans ?_
   rw [add_comm]; exact add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self) hdl
 have hle:=h_199 c hKt hKt_sub (f:=f) (wf:=wf)
   (α:=fun L M x=>βf x*h_141 (c.v x) L M) hCf0 hCf
   (fun L' M=>hβ_c.mul (h_147 c.hv_cd L' M).continuousOn) hwf_m
   (fun L'=>by
     filter_upwards [ae_restrict_mem hr.openSet.measurableSet] with x hxΩ
     by_cases hx:x ∈ c.φ.source ∧ c.φ x ∈ K_tgt
     · have hxt:c.φ x ∈ c.φ.target ∧ ⟪c.e,c.φ x⟫_ℝ < 0:=⟨c.φ.map_source hx.1,(c.hΩ_src x hx.1).mp hxΩ⟩
       have hnz:βf x ≠ 0:=hβ_nz x hx.1
       simp only [if_pos hx,wf,if_pos hxt,c.φ.left_inv hx.1]
       have hrec:=congrFun (p65 (c.hgood x hx.1).1 (fun I=>f I x)) L'
       rw [h_142] at hrec
       calc f L' x=∑ M,h_141 (c.v x) L' M*p58 (c.v x) (fun I=>f I x) M:=hrec.symm
         _ = ∑ M,βf x*h_141 (c.v x) L' M*((βf x)⁻¹ * p58 (c.v x) (fun I=>f I x) M) :=
             fSC fun M _=>by field_simp [hnz]
     · have h0:f L' x=0:=zNT fun hm=>by
         rcases hf_ts L' hm with ⟨y,hy,rfl⟩
         exact hx ⟨c.φ.map_target (hKt_sub hy),by rwa [c.φ.right_inv (hKt_sub hy)]⟩
       simp [h0,hx])
   (fun M=>ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨(hg_lp M).eLpNorm_ne_top,ofReal_ne_top⟩) (htri M)) L
 refine hle.trans ?_
 have hbd (M:Idx n):(eLpNorm (wf M) 2 (volume.restrict S1)).toReal ≤ BM M:=by
   have h1:=toReal_mono (ENNReal.add_ne_top.mpr ⟨(hg_lp M).eLpNorm_ne_top,ofReal_ne_top⟩) (htri M)
   rw [toReal_add (hg_lp M).eLpNorm_ne_top ofReal_ne_top,ENNReal.toReal_ofReal zero_le_one] at h1
   exact h1.trans (hBM M)
 calc ∑ M,Cf L M*(eLpNorm (wf M) 2 (volume.restrict S1)).toReal
     ≤ ∑ M,Cf L M*BM M:=sum_le_sum fun M _=>mul_le_mul_of_nonneg_left (hbd M) (hCf0 L M)
   _ ≤ ∑ M,(∑ L':Idx n,∑ M':Idx n,Cf L' M')*BM M:=sum_le_sum fun M _ =>
       mul_le_mul_of_nonneg_right
         ((single_le_sum (fun M' _=>hCf0 L M') (Finset.mem_univ M)).trans
           (single_le_sum (fun L' _=>sum_nonneg fun M' _=>hCf0 L' M') (Finset.mem_univ L))) (hBM0 M)
   _ = (∑ L':Idx n,∑ M':Idx n,Cf L' M') * ∑ M:Idx n,BM M:=by rw [← mul_sum]
theorem h_201 {r:E n → ℝ} (c:ChartData Ω r)
   {q:ℕ} {s:formDomain Ω q}
   {K₁:Set (E n)} (hK₁:IsCompact K₁)
   {δ₀:ℝ} (hδ₀:0 < δ₀) (hthick:thickening (4 * δ₀) K₁ ⊆ c.φ.target)
   {um:Form n}
   (hw_m:∀ I,Measurable (h_157 c um I)) (hw_lp:∀ I,MemLp (h_157 c um I) 2 volume)
   {ε δ:ℝ} (hε0:0 < ε) (hδ0:0 < δ)
   (htm_m:∀ I,Measurable (p91 c.e ε (h_157 c um I)))
   (hs_u:Rep (graphForm Ω q s) (fun J x=>if x ∈ c.φ.source then
     p58 (c.v x) (fun I=>h_108 c.e (h_191 c.k I * δ) (δ / 4) (p91 c.e ε (h_157 c um I)) (c.φ x)) J else 0))
   (hu_ts:∀ J,tsupport (fun x=>if x ∈ c.φ.source then
     p58 (c.v x) (fun I=>h_108 c.e (h_191 c.k I * δ) (δ / 4) (p91 c.e ε (h_157 c um I)) (c.φ x)) J else 0) ⊆
     c.φ.symm '' cthickening (3 * δ₀ / 4) K₁)
   {Cpu:Idx n → Idx n → ℝ} (hCpu0:∀ J I,0 ≤ Cpu J I)
   (hCpu:∀ J I,∀ {S:Set (E n)},cthickening (3 * δ₀ / 4) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0} ⊆ S →
     ∀ {a b:E n → ℂ},
     (∀ x ∈ Ω,x ∈ c.φ.source ∧ c.φ x ∈ cthickening (3 * δ₀ / 4) K₁ → ‖a x‖ ≤ ‖h_141 (c.v x) J I‖ * ‖b (c.φ x)‖) →
     (∀ x ∈ Ω,¬(x ∈ c.φ.source ∧ c.φ x ∈ cthickening (3 * δ₀ / 4) K₁) → a x=0) →
     eLpNorm a 2 (volume.restrict Ω) ≤ ofReal (Cpu J I)*eLpNorm b 2 (volume.restrict S)) (J:Idx n) :
   ‖s.val.ofLp.1 J‖ ≤ (∑ J':Idx n,∑ I:Idx n,Cpu J' I) * ∑ I:Idx n,(eLpNorm (h_157 c um I) 2 volume).toReal:=by
 let w:=h_157 c um
 let Cu_tot:=∑ J':Idx n,∑ I:Idx n,Cpu J' I
 let K_tgt:Set (E n):=cthickening (3 * δ₀ / 4) K₁
 have hKt_comp:IsCompact K_tgt:=hK₁.cthickening
 have hKt_sub:K_tgt ⊆ c.φ.target :=
   (cthickening_subset_thickening' hδ₀ (by linarith) K₁).trans
     ((thickening_mono (by linarith) K₁).trans hthick)
 let wεδ:Form n:=fun I=>h_108 c.e (h_191 c.k I * δ) (δ / 4) (p91 c.e ε (w I))
 let uεδ:Form n:=fun J x=>if x ∈ c.φ.source then p58 (c.v x) (fun I=>wεδ I (c.φ x)) J else 0
 have htm_lp (I:Idx n):=p93 c.e hε0 (hw_m I) (hw_lp I)
 have hσ4:(0:ℝ) < δ / 4:=div_pos hδ0 (by norm_num)
 have hwεδ_lp (I:Idx n):=h_110 c.e (h_191 c.k I * δ) hσ4 (htm_m I) (htm_lp I).1
 have hwεδ_m (I:Idx n):Measurable (wεδ I) :=
   (h_109 c.e (h_191 c.k I * δ) hσ4 (htm_lp I).1).continuous.measurable
 change ‖graphForm Ω q s J‖ ≤ _
 rw [Lp.norm_def,eLpNorm_congr_ae (hs_u J)]
 have hle:=h_199 c hKt_comp hKt_sub (f:=uεδ) (wf:=wεδ)
   (α:=fun J I x=>h_141 (c.v x) J I) hCpu0 (fun J I=>hCpu J I (subset_univ _))
   (fun J I=>(h_147 c.hv_cd J I).continuousOn) hwεδ_m
   (fun J'=>evA fun x=>by
     by_cases hx:x ∈ c.φ.source ∧ c.φ x ∈ K_tgt
     · simp only [uεδ,if_pos hx.1,if_pos hx,h_142]
     · have h0:uεδ J' x=0:=zNT fun hm=>by
         rcases hu_ts J' hm with ⟨y,hy,rfl⟩
         exact hx ⟨c.φ.map_target (hKt_sub hy),by rwa [c.φ.right_inv (hKt_sub hy)]⟩
       simp [h0,hx])
   (fun I=>by rw [Measure.restrict_univ]; exact (hwεδ_lp I).1.eLpNorm_ne_top) J
 rw [Measure.restrict_univ] at hle
 refine hle.trans ?_
 have hw_bd (I:Idx n):(eLpNorm (wεδ I) 2 volume).toReal ≤ (eLpNorm (w I) 2 volume).toReal :=
   toReal_mono (hw_lp I).eLpNorm_ne_top ((hwεδ_lp I).2.trans (htm_lp I).2)
 calc ∑ I,Cpu J I*(eLpNorm (wεδ I) 2 volume).toReal
     ≤ ∑ I,Cpu J I*(eLpNorm (w I) 2 volume).toReal:=sum_le_sum fun I _=>mul_le_mul_of_nonneg_left (hw_bd I) (hCpu0 J I)
   _ ≤ ∑ I,Cu_tot*(eLpNorm (w I) 2 volume).toReal:=sum_le_sum fun I _=>mul_le_mul_of_nonneg_right
         ((single_le_sum (fun I' _=>hCpu0 J I') (Finset.mem_univ I)).trans
           (single_le_sum (fun J' _=>sum_nonneg fun I' _=>hCpu0 J' I') (Finset.mem_univ J))) toReal_nonneg
   _ = Cu_tot * ∑ I,(eLpNorm (w I) 2 volume).toReal:=by rw [← mul_sum]
theorem h_202 {r:E n → ℝ} (hr:Definer Ω r) (c:ChartData Ω r)
   {q:ℕ} {z s:formDomain Ω q}
   {K₀:Set (E n)} (hK₀_sub:K₀ ⊆ c.φ.source)
   {K₁:Set (E n)} (hK₁:IsCompact K₁) (hK₁_eq:K₁ = c.φ '' K₀)
   {δ₀:ℝ} (hδ₀:0 < δ₀) (hthick:thickening (4 * δ₀) K₁ ⊆ c.φ.target)
   {um:Form n} (hum_ae:∀ J,(output Ω (graphForm Ω q z) J:E n → ℂ) =ᵐ[volume] um J)
   (hum_out:∀ J x,x ∉ K₀ → um J x=0)
   (hw_m:∀ I,Measurable (h_157 c um I)) (hw_lp:∀ I,MemLp (h_157 c um I) 2 volume)
   {ε δ τ:ℝ} (hε0:0 < ε) (hδ0:0 < δ)
   (htm_m:∀ I,Measurable (p91 c.e ε (h_157 c um I)))
   (hs_u:Rep (graphForm Ω q s) (fun J x=>if x ∈ c.φ.source then
     p58 (c.v x) (fun I=>h_108 c.e (h_191 c.k I * δ) (δ / 4) (p91 c.e ε (h_157 c um I)) (c.φ x)) J else 0))
   (hu_ts:∀ J,tsupport (fun x=>if x ∈ c.φ.source then
     p58 (c.v x) (fun I=>h_108 c.e (h_191 c.k I * δ) (δ / 4) (p91 c.e ε (h_157 c um I)) (c.φ x)) J else 0) ⊆
     c.φ.symm '' cthickening (3 * δ₀ / 4) K₁)
   (herr_u:(∑ I:Idx n,(eLpNorm (fun y =>
     h_108 c.e (h_191 c.k I * δ) (δ / 4) (p91 c.e ε (h_157 c um I)) y -
     p91 c.e ε (h_157 c um I) y) 2 volume).toReal) < τ)
   {Cpu:Idx n → Idx n → ℝ} (hCpu0:∀ J I,0 ≤ Cpu J I)
   (hCpu:∀ J I,∀ {S:Set (E n)},cthickening (3 * δ₀ / 4) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0} ⊆ S →
     ∀ {a b:E n → ℂ},
     (∀ x ∈ Ω,x ∈ c.φ.source ∧ c.φ x ∈ cthickening (3 * δ₀ / 4) K₁ → ‖a x‖ ≤ ‖h_141 (c.v x) J I‖ * ‖b (c.φ x)‖) →
     (∀ x ∈ Ω,¬(x ∈ c.φ.source ∧ c.φ x ∈ cthickening (3 * δ₀ / 4) K₁) → a x=0) →
     eLpNorm a 2 (volume.restrict Ω) ≤ ofReal (Cpu J I)*eLpNorm b 2 (volume.restrict S)) (J:Idx n) :
   ‖(graphForm Ω q s - graphForm Ω q z) J‖ ≤
     (∑ J':Idx n,∑ I:Idx n,Cpu J' I) *
       (τ + ∑ I:Idx n,(eLpNorm (fun y=>p91 c.e ε (h_157 c um I) y - h_157 c um I y) 2 volume).toReal):=by
 let w:=h_157 c um
 let Cu_tot:=∑ J':Idx n,∑ I:Idx n,Cpu J' I
 have hCu0:0 ≤ Cu_tot:=sum_nonneg fun J' _=>sum_nonneg fun I _=>hCpu0 J' I
 let K_tgt:Set (E n):=cthickening (3 * δ₀ / 4) K₁
 have hKt_comp:IsCompact K_tgt:=hK₁.cthickening
 have hKt_sub:K_tgt ⊆ c.φ.target :=
   (cthickening_subset_thickening' hδ₀ (by linarith) K₁).trans
     ((thickening_mono (by linarith) K₁).trans hthick)
 let wεδ:Form n:=fun I=>h_108 c.e (h_191 c.k I * δ) (δ / 4) (p91 c.e ε (w I))
 let uεδ:Form n:=fun J x=>if x ∈ c.φ.source then p58 (c.v x) (fun I=>wεδ I (c.φ x)) J else 0
 have htm_lp (I:Idx n):=p93 c.e hε0 (hw_m I) (hw_lp I)
 have hσ4:(0:ℝ) < δ / 4:=div_pos hδ0 (by norm_num)
 have hwεδ_lp (I:Idx n):=h_110 c.e (h_191 c.k I * δ) hσ4 (htm_m I) (htm_lp I).1
 have hwεδ_m (I:Idx n):Measurable (wεδ I) :=
   (h_109 c.e (h_191 c.k I * δ) hσ4 (htm_lp I).1).continuous.measurable
 rw [Lp.norm_def]
 have hae_sub:(⇑((graphForm Ω q s - graphForm Ω q z) J):E n → ℂ) =ᵐ[volume.restrict Ω]
     fun x=>uεδ J x - um J x:=by
   have hrest:(output Ω (graphForm Ω q z) J:E n → ℂ) =ᵐ[volume.restrict Ω] um J :=
     ae_restrict_of_ae (hum_ae J)
   filter_upwards [Lp.coeFn_sub (graphForm Ω q s J) (graphForm Ω q z J),
     hs_u J,output_rep hr.openSet.measurableSet (graphForm Ω q z) J,hrest] with x h1 h2 h3 h4
   change (graphForm Ω q s J - graphForm Ω q z J) x = _
   rw [h1,Pi.sub_apply,h2,h3,h4]
 rw [eLpNorm_congr_ae hae_sub]
 have hle:=h_199 c hKt_comp hKt_sub
   (f:=fun J' x=>uεδ J' x - um J' x) (wf:=fun I y=>wεδ I y - w I y)
   (α:=fun J' I x=>h_141 (c.v x) J' I) hCpu0 (fun J' I=>hCpu J' I (subset_univ _))
   (fun J' I=>(h_147 c.hv_cd J' I).continuousOn)
   (fun I=>(hwεδ_m I).sub (hw_m I))
   (fun J'=>by
     filter_upwards [ae_restrict_mem hr.openSet.measurableSet] with x hxΩ
     by_cases hx:x ∈ c.φ.source ∧ c.φ x ∈ K_tgt
     · have hxt:c.φ x ∈ c.φ.target ∧ ⟪c.e,c.φ x⟫_ℝ < 0:=⟨c.φ.map_source hx.1,(c.hΩ_src x hx.1).mp hxΩ⟩
       have hu_rec:um J' x=∑ I,h_141 (c.v x) J' I*w I (c.φ x):=by
         have h1:=(congrFun (p65 (c.hgood x hx.1).1 (fun I=>um I x)) J').symm
         rw [h_142] at h1
         exact h1.trans (fSC fun I _=>by simp [w,h_157,hxt,c.φ.left_inv hx.1])
       simp only [if_pos hx,uεδ,if_pos hx.1,h_142]
       rw [hu_rec,← sum_sub_distrib]
       refine fSC fun I _=>by ring
     · have h0u:uεδ J' x=0:=zNT fun hm=>by
         rcases hu_ts J' hm with ⟨y,hy,rfl⟩
         exact hx ⟨c.φ.map_target (hKt_sub hy),by rwa [c.φ.right_inv (hKt_sub hy)]⟩
       have h0m:um J' x=0:=by
         by_cases hxK:x ∈ K₀
         · exfalso
           have hx1:c.φ x ∈ K₁:=hK₁_eq ▸ ⟨x,hxK,rfl⟩
           exact hx ⟨hK₀_sub hxK,Metric.self_subset_cthickening K₁ hx1⟩
         · exact hum_out J' x hxK
       simp [h0u,h0m,hx])
   (fun I=>by rw [Measure.restrict_univ]; exact ((hwεδ_lp I).1.sub (hw_lp I)).eLpNorm_ne_top) J
 rw [Measure.restrict_univ] at hle
 refine hle.trans ?_
 have htri (I:Idx n):(eLpNorm (fun y=>wεδ I y - w I y) 2 volume).toReal ≤
     (eLpNorm (fun y=>wεδ I y - p91 c.e ε (w I) y) 2 volume).toReal +
     (eLpNorm (fun y=>p91 c.e ε (w I) y - w I y) 2 volume).toReal:=by
   have heq:(fun y=>wεδ I y - w I y)=(fun y=>wεδ I y - p91 c.e ε (w I) y) +
       (fun y=>p91 c.e ε (w I) y - w I y):=by funext y; simp
   have h1:MemLp (fun y=>wεδ I y - p91 c.e ε (w I) y) 2 volume:=(hwεδ_lp I).1.sub (htm_lp I).1
   have h2:MemLp (fun y=>p91 c.e ε (w I) y - w I y) 2 volume:=(htm_lp I).1.sub (hw_lp I)
   have hle_enn:eLpNorm (fun y=>wεδ I y - w I y) 2 volume ≤
       eLpNorm (fun y=>wεδ I y - p91 c.e ε (w I) y) 2 volume +
       eLpNorm (fun y=>p91 c.e ε (w I) y - w I y) 2 volume:=by
     rw [heq]; exact eLpNorm_add_le h1.aestronglyMeasurable h2.aestronglyMeasurable (by norm_num)
   have hle':=toReal_mono (ENNReal.add_ne_top.mpr ⟨h1.eLpNorm_ne_top,h2.eLpNorm_ne_top⟩) hle_enn
   rwa [toReal_add h1.eLpNorm_ne_top h2.eLpNorm_ne_top] at hle'
 calc ∑ I,Cpu J I*(eLpNorm (fun y=>wεδ I y - w I y) 2 volume).toReal
     ≤ ∑ I,Cu_tot*((eLpNorm (fun y=>wεδ I y - p91 c.e ε (w I) y) 2 volume).toReal +
         (eLpNorm (fun y=>p91 c.e ε (w I) y - w I y) 2 volume).toReal):=by
         refine sum_le_sum fun I _=>?_
         calc Cpu J I*(eLpNorm (fun y=>wεδ I y - w I y) 2 volume).toReal
             ≤ Cpu J I*((eLpNorm (fun y=>wεδ I y - p91 c.e ε (w I) y) 2 volume).toReal +
                 (eLpNorm (fun y=>p91 c.e ε (w I) y - w I y) 2 volume).toReal) :=
               mul_le_mul_of_nonneg_left (htri I) (hCpu0 J I)
           _ ≤ Cu_tot * _:=mul_le_mul_of_nonneg_right
               ((single_le_sum (fun I' _=>hCpu0 J I') (Finset.mem_univ I)).trans
                 (single_le_sum (fun J' _=>sum_nonneg fun I' _=>hCpu0 J' I') (Finset.mem_univ J)))
               (add_nonneg toReal_nonneg toReal_nonneg)
   _ = Cu_tot*((∑ I,(eLpNorm (fun y=>wεδ I y - p91 c.e ε (w I) y) 2 volume).toReal) +
         ∑ I,(eLpNorm (fun y=>p91 c.e ε (w I) y - w I y) 2 volume).toReal):=by
         rw [← mul_sum,sum_add_distrib]
   _ ≤ Cu_tot*(τ + ∑ I,(eLpNorm (fun y=>p91 c.e ε (w I) y - w I y) 2 volume).toReal) :=
         mul_le_mul_of_nonneg_left (add_le_add herr_u.le le_rfl) hCu0
theorem h_203 {q:ℕ} (s:formDomain Ω q) {B1 B2 B3:ℝ}
   (h1:∀ J,‖s.val.ofLp.1 J‖ ≤ B1)
   (h2:∀ L,‖s.val.ofLp.2.ofLp.1 L‖ ≤ B2)
   (h3:∀ K,‖s.val.ofLp.2.ofLp.2 K‖ ≤ B3) :
   ‖s‖ ≤ √(Fintype.card (Idx n)*B1 ^ 2+Fintype.card (Idx n)*B2 ^ 2+Fintype.card (Idx n)*B3 ^ 2):=by
 apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
 rw [Real.sq_sqrt (by positivity),formDomain_norm s,
   PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
 have s1:(∑ J:Idx n,‖s.val.ofLp.1 J‖ ^ 2) ≤ Fintype.card (Idx n)*B1 ^ 2:=by
   calc ∑ J:Idx n,‖s.val.ofLp.1 J‖ ^ 2
       ≤ ∑ _J:Idx n,B1 ^ 2:=sum_le_sum fun J _=>pow_le_pow_left₀ (nNN _) (h1 J) 2
     _ = Fintype.card (Idx n)*B1 ^ 2:=by simp
 have s2:(∑ L:Idx n,‖s.val.ofLp.2.ofLp.1 L‖ ^ 2) ≤ Fintype.card (Idx n)*B2 ^ 2:=by
   calc ∑ L:Idx n,‖s.val.ofLp.2.ofLp.1 L‖ ^ 2
       ≤ ∑ _L:Idx n,B2 ^ 2:=sum_le_sum fun L _=>pow_le_pow_left₀ (nNN _) (h2 L) 2
     _ = Fintype.card (Idx n)*B2 ^ 2:=by simp
 have s3:(∑ K:Idx n,‖s.val.ofLp.2.ofLp.2 K‖ ^ 2) ≤ Fintype.card (Idx n)*B3 ^ 2:=by
   calc ∑ K:Idx n,‖s.val.ofLp.2.ofLp.2 K‖ ^ 2
       ≤ ∑ _K:Idx n,B3 ^ 2:=sum_le_sum fun K _=>pow_le_pow_left₀ (nNN _) (h3 K) 2
     _ = Fintype.card (Idx n)*B3 ^ 2:=by simp
 linarith
theorem h_204 {r:E n → ℝ} (hr:Definer Ω r) (c:ChartData Ω r)
   {K₁:Set (E n)} {δ₀:ℝ} (hδ₀:0 < δ₀)
   {η:E n → ℝ} (hη:ContDiff ℝ ∞ η) (hηcs:HasCompactSupport η)
   (hηsub:tsupport η ⊆ c.φ.target)
   {w g₁ g₂:Form n}
   (hwh1:WeakHalf c.e (thickening (3 * δ₀) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0})
     (P1 c) (n+n) (h_148 c.he) (A1 c η) (B1 c η) w g₁)
   (hwh2:WeakHalf c.e (thickening (3 * δ₀) K₁)
     (P2 c) (n+n) (h_148 c.he) (A2 c η) (B2 c η) w g₂)
   {C₁ C₂:ℝ}
   (hC₁:∀ {W W₀:Set (E n)} {w g:Form n} {ε:ℝ},0 < ε →
     (∀ f:E n → ℂ,HasCompactSupport f → tsupport f ⊆ W₀ → tsupport (p91 c.e ε f) ⊆ W) →
     WeakHalf c.e W (P1 c) (n+n) (h_148 c.he) (A1 c η) (B1 c η) w g →
     ∃ gε:Form n,WeakHalf c.e W₀ (P1 c) (n+n) (h_148 c.he) (A1 c η) (B1 c η) (fun J=>p91 c.e ε (w J)) gε ∧
       ∀ L,(eLpNorm (gε L) 2 volume).toReal ≤ (eLpNorm (g L) 2 volume).toReal+C₁ * ∑ J,(eLpNorm (w J) 2 volume).toReal)
   (hC₂:∀ {W W₀:Set (E n)} {w g:Form n} {ε:ℝ},0 < ε →
     (∀ f:E n → ℂ,HasCompactSupport f → tsupport f ⊆ W₀ → tsupport (p91 c.e ε f) ⊆ W) →
     WeakHalf c.e W (P2 c) (n+n) (h_148 c.he) (A2 c η) (B2 c η) w g →
     ∃ gε:Form n,WeakHalf c.e W₀ (P2 c) (n+n) (h_148 c.he) (A2 c η) (B2 c η) (fun J=>p91 c.e ε (w J)) gε ∧
       ∀ K,(eLpNorm (gε K) 2 volume).toReal ≤ (eLpNorm (g K) 2 volume).toReal+C₂ * ∑ J,(eLpNorm (w J) 2 volume).toReal)
   {ε:ℝ} (hε0:0 < ε) (hε4:ε < δ₀ / 4) {τ:ℝ} (hτ:0 < τ) :
   ∃ g₁ε g₂ε:Form n,∃ δ:ℝ,0 < δ ∧ δ < δ₀ / 4 ∧
     WeakHalf c.e (thickening (2 * δ₀) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0})
       (P1 c) (n+n) (h_148 c.he) (A1 c η) (B1 c η) (fun J=>p91 c.e ε (w J)) g₁ε ∧
     WeakHalf c.e (thickening (2 * δ₀) K₁)
       (P2 c) (n+n) (h_148 c.he) (A2 c η) (B2 c η) (fun J=>p91 c.e ε (w J)) g₂ε ∧
     (∀ L,(eLpNorm (g₁ε L) 2 volume).toReal ≤ (eLpNorm (g₁ L) 2 volume).toReal+C₁ * ∑ J,(eLpNorm (w J) 2 volume).toReal) ∧
     (∀ K,(eLpNorm (g₂ε K) 2 volume).toReal ≤ (eLpNorm (g₂ K) 2 volume).toReal+C₂ * ∑ J,(eLpNorm (w J) 2 volume).toReal) ∧
     (∀ L,eLpNorm (bErr c.e c.k (n+n) (h_148 c.he) (A1 c η) (B1 c η) ε δ (-1) w
       (h_129 c.e ε (n+n) (h_148 c.he) (A1 c η) (B1 c η) w g₁ε) L) 2 volume < ofReal 1) ∧
     (∀ K,eLpNorm (bErr c.e c.k (n+n) (h_148 c.he) (A2 c η) (B2 c η) ε δ 1 w
       (h_129 c.e ε (n+n) (h_148 c.he) (A2 c η) (B2 c η) w g₂ε) K) 2 volume < ofReal 1) ∧
     (∑ I:Idx n,(eLpNorm (fun y=>h_108 c.e (h_191 c.k I * δ) (δ / 4) (p91 c.e ε (w I)) y -
       p91 c.e ε (w I) y) 2 volume).toReal) < τ:=by
 have hct_23:cthickening ε (thickening (2 * δ₀) K₁) ⊆ thickening (3 * δ₀) K₁ :=
   (h_125 (Metric.thickening_subset_cthickening _ _)).trans
     ((h_192 hε0.le (by positivity)).trans
       (cthickening_subset_thickening' (by positivity) (by linarith) K₁))
 obtain ⟨g₁ε,hwh1ε,hg₁_bd⟩:=hC₁ hε0 (fun f hf hsub=>h_186 c.e hε0 hct_23 hf hsub) hwh1
 obtain ⟨g₂ε,hwh2ε,hg₂_bd⟩:=hC₂ hε0
   (fun f _ hsub=>(p95 c.e hε0).trans ((h_125 hsub).trans hct_23)) hwh2
 have hh1 (L:Idx n):=h_130 c.e (h_167 c hη hηcs hηsub) (h_168 hr.smooth c hη hηcs hηsub)
   hε0 hwh1.w_meas hwh1.w_lp hwh1ε L
 have hh2 (K:Idx n):=h_130 c.e (h_169 c hη hηcs hηsub) (h_170 hr.smooth c hη hηcs hηsub)
   hε0 hwh2.w_meas hwh2.w_lp hwh2ε K
 let h1F:Form n:=h_129 c.e ε (n+n) (h_148 c.he) (A1 c η) (B1 c η) w g₁ε
 let h2F:Form n:=h_129 c.e ε (n+n) (h_148 c.he) (A2 c η) (B2 c η) w g₂ε
 have hev_d (L:Idx n):∀ᶠ δ in 𝓝[>] (0:ℝ),
     eLpNorm (bErr c.e c.k (n+n) (h_148 c.he) (A1 c η) (B1 c η) ε δ (-1) w h1F L) 2 volume < ofReal 1 :=
   (h_198 c.e c.k (n+n) (h_148 c.he) (A1 c η) (B1 c η) (h_167 c hη hηcs hηsub)
     (h_168 hr.smooth c hη hηcs hηsub) hε0 (-1) hwh1.w_meas hwh1.w_lp (fun L'=>(hh1 L').1)
     (fun L'=>(hh1 L').2.1) L).eventually (gt_mem_nhds (by simp))
 have hev_a (K:Idx n):∀ᶠ δ in 𝓝[>] (0:ℝ),
     eLpNorm (bErr c.e c.k (n+n) (h_148 c.he) (A2 c η) (B2 c η) ε δ 1 w h2F K) 2 volume < ofReal 1 :=
   (h_198 c.e c.k (n+n) (h_148 c.he) (A2 c η) (B2 c η) (h_169 c hη hηcs hηsub)
     (h_170 hr.smooth c hη hηcs hηsub) hε0 1 hwh2.w_meas hwh2.w_lp (fun K'=>(hh2 K').1)
     (fun K'=>(hh2 K').2.1) K).eventually (gt_mem_nhds (by simp))
 have hev_u:∀ᶠ δ in 𝓝[>] (0:ℝ),
     (∑ I:Idx n,(eLpNorm (fun y=>h_108 c.e (h_191 c.k I * δ) (δ / 4) (p91 c.e ε (w I)) y -
       p91 c.e ε (w I) y) 2 volume).toReal) < τ:=by
   have ht:Tendsto (fun δ=>∑ I:Idx n,(eLpNorm (fun y =>
       h_108 c.e (h_191 c.k I * δ) (δ / 4) (p91 c.e ε (w I)) y - p91 c.e ε (w I) y) 2 volume).toReal) (𝓝[>] 0) (𝓝 0):=by
     simpa using tendsto_finsetSum (Finset.univ:Finset (Idx n)) fun I _ =>
       h_197 c.e (h_191 c.k I) (hwh1ε.w_meas I) (hwh1ε.w_lp I)
   exact ht.eventually (gt_mem_nhds hτ)
 have hev_pos:∀ᶠ δ in 𝓝[>] (0:ℝ),0 < δ:=self_mem_nhdsWithin
 have hev_lt:∀ᶠ δ in 𝓝[>] (0:ℝ),δ < δ₀ / 4:=nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
 obtain ⟨δ,⟨hδ0,hδ4⟩,herr_d,herr_a,herr_u⟩ :=
   ((hev_pos.and hev_lt).and ((eventually_all.mpr hev_d).and ((eventually_all.mpr hev_a).and hev_u))).exists
 exact ⟨g₁ε,g₂ε,δ,hδ0,hδ4,hwh1ε,hwh2ε,hg₁_bd,hg₂_bd,herr_d,herr_a,herr_u⟩
theorem h_205 {r:E n → ℝ} (hr:Definer Ω r) (hb:Bornology.IsBounded Ω)
   {q:ℕ} (hq:1 ≤ q) (c:ChartData Ω r) {z:formDomain Ω q}
   {K₀:Set (E n)} (hK₀_sub:K₀ ⊆ c.φ.source)
   {K₁:Set (E n)} (hK₁:IsCompact K₁) (hK₁_eq:K₁ = c.φ '' K₀)
   {δ₀:ℝ} (hδ₀:0 < δ₀) (hthick:thickening (4 * δ₀) K₁ ⊆ c.φ.target)
   {η:E n → ℝ} (hη:ContDiff ℝ ∞ η) (hηcs:HasCompactSupport η)
   (hηsub:tsupport η ⊆ c.φ.target) (hη1:∀ y ∈ thickening (3 * δ₀) K₁,η y=1)
   {um:Form n} (hum_ae:∀ J,(output Ω (graphForm Ω q z) J:E n → ℂ) =ᵐ[volume] um J)
   (hum_out:∀ J x,x ∉ K₀ → um J x=0)
   {g₁ g₂:Form n}
   (hwh1:WeakHalf c.e (thickening (3 * δ₀) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0})
     (P1 c) (n+n) (h_148 c.he) (A1 c η) (B1 c η) (h_157 c um) g₁)
   (hwh2:WeakHalf c.e (thickening (3 * δ₀) K₁)
     (P2 c) (n+n) (h_148 c.he) (A2 c η) (B2 c η) (h_157 c um) g₂)
   (hw_supp_pt:∀ J y,y ∉ K₁ → h_157 c um J y=0)
   (hw_neg_pt:∀ J y,0 ≤ ⟪c.e,y⟫_ℝ → h_157 c um J y=0)
   (hw_deg_pt:∀ J,J.card ≠ q → h_157 c um J=0)
   {C₁ C₂:ℝ} (hC₁0:0 ≤ C₁) (hC₂0:0 ≤ C₂)
   (hC₁:∀ {W W₀:Set (E n)} {w g:Form n} {ε:ℝ},0 < ε →
     (∀ f:E n → ℂ,HasCompactSupport f → tsupport f ⊆ W₀ → tsupport (p91 c.e ε f) ⊆ W) →
     WeakHalf c.e W (P1 c) (n+n) (h_148 c.he) (A1 c η) (B1 c η) w g →
     ∃ gε:Form n,WeakHalf c.e W₀ (P1 c) (n+n) (h_148 c.he) (A1 c η) (B1 c η) (fun J=>p91 c.e ε (w J)) gε ∧
       ∀ L,(eLpNorm (gε L) 2 volume).toReal ≤ (eLpNorm (g L) 2 volume).toReal+C₁ * ∑ J,(eLpNorm (w J) 2 volume).toReal)
   (hC₂:∀ {W W₀:Set (E n)} {w g:Form n} {ε:ℝ},0 < ε →
     (∀ f:E n → ℂ,HasCompactSupport f → tsupport f ⊆ W₀ → tsupport (p91 c.e ε f) ⊆ W) →
     WeakHalf c.e W (P2 c) (n+n) (h_148 c.he) (A2 c η) (B2 c η) w g →
     ∃ gε:Form n,WeakHalf c.e W₀ (P2 c) (n+n) (h_148 c.he) (A2 c η) (B2 c η) (fun J=>p91 c.e ε (w J)) gε ∧
       ∀ K,(eLpNorm (gε K) 2 volume).toReal ≤ (eLpNorm (g K) 2 volume).toReal+C₂ * ∑ J,(eLpNorm (w J) 2 volume).toReal)
   {Cpu Cpd Cpa:Idx n → Idx n → ℝ}
   (hCpu0:∀ J I,0 ≤ Cpu J I) (hCpd0:∀ L M,0 ≤ Cpd L M) (hCpa0:∀ K M,0 ≤ Cpa K M)
   (hCpu:∀ J I,∀ {S:Set (E n)},cthickening (3 * δ₀ / 4) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0} ⊆ S →
     ∀ {a b:E n → ℂ},
     (∀ x ∈ Ω,x ∈ c.φ.source ∧ c.φ x ∈ cthickening (3 * δ₀ / 4) K₁ → ‖a x‖ ≤ ‖h_141 (c.v x) J I‖ * ‖b (c.φ x)‖) →
     (∀ x ∈ Ω,¬(x ∈ c.φ.source ∧ c.φ x ∈ cthickening (3 * δ₀ / 4) K₁) → a x=0) →
     eLpNorm a 2 (volume.restrict Ω) ≤ ofReal (Cpu J I)*eLpNorm b 2 (volume.restrict S))
   (hCpd:∀ L M,∀ {S:Set (E n)},cthickening (3 * δ₀ / 4) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0} ⊆ S →
     ∀ {a b:E n → ℂ},
     (∀ x ∈ Ω,x ∈ c.φ.source ∧ c.φ x ∈ cthickening (3 * δ₀ / 4) K₁ → ‖a x‖ ≤ ‖c.β x*h_141 (c.v x) L M‖ * ‖b (c.φ x)‖) →
     (∀ x ∈ Ω,¬(x ∈ c.φ.source ∧ c.φ x ∈ cthickening (3 * δ₀ / 4) K₁) → a x=0) →
     eLpNorm a 2 (volume.restrict Ω) ≤ ofReal (Cpd L M)*eLpNorm b 2 (volume.restrict S))
   (hCpa:∀ K M,∀ {S:Set (E n)},cthickening (3 * δ₀ / 4) K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0} ⊆ S →
     ∀ {a b:E n → ℂ},
     (∀ x ∈ Ω,x ∈ c.φ.source ∧ c.φ x ∈ cthickening (3 * δ₀ / 4) K₁ → ‖a x‖ ≤ ‖conj (c.β x)*h_141 (c.v x) K M‖ * ‖b (c.φ x)‖) →
     (∀ x ∈ Ω,¬(x ∈ c.φ.source ∧ c.φ x ∈ cthickening (3 * δ₀ / 4) K₁) → a x=0) →
     eLpNorm a 2 (volume.restrict Ω) ≤ ofReal (Cpa K M)*eLpNorm b 2 (volume.restrict S))
   {ε:ℝ} (hε0:0 < ε) (hε4:ε < δ₀ / 4) {τ:ℝ} (hτ:0 < τ) :
   let w:=h_157 c um
   let Bw:=∑ J:Idx n,(eLpNorm (w J) 2 volume).toReal
   let Bg1:=∑ L:Idx n,((eLpNorm (g₁ L) 2 volume).toReal+C₁ * Bw+1)
   let Bg2:=∑ K:Idx n,((eLpNorm (g₂ K) 2 volume).toReal+C₂ * Bw+1)
   let Cu_tot:=∑ J:Idx n,∑ I:Idx n,Cpu J I
   let Cd_tot:=∑ L:Idx n,∑ M:Idx n,Cpd L M
   let Ca_tot:=∑ K:Idx n,∑ M:Idx n,Cpa K M
   ∃ s:formDomain Ω q,s ∈ smoothSpace Ω q ∧
     ‖s‖ ≤ √(Fintype.card (Idx n)*(Cu_tot*Bw) ^ 2 +
       Fintype.card (Idx n)*(Cd_tot*Bg1) ^ 2+Fintype.card (Idx n)*(Ca_tot*Bg2) ^ 2) ∧
     ∀ J:Idx n,‖(graphForm Ω q s - graphForm Ω q z) J‖ ≤
       Cu_tot*(τ + ∑ I:Idx n,(eLpNorm (fun y=>p91 c.e ε (w I) y - w I y) 2 volume).toReal):=by
 intro w Bw Bg1 Bg2 Cu_tot Cd_tot Ca_tot
 have hBw0:0 ≤ Bw:=sum_nonneg fun _ _=>toReal_nonneg
 let K_tgt:Set (E n):=cthickening (3 * δ₀ / 4) K₁
 have hKt_comp:IsCompact K_tgt:=hK₁.cthickening
 have hKt_th1:K_tgt ⊆ thickening δ₀ K₁:=cthickening_subset_thickening' hδ₀ (by linarith) K₁
 have hKt_sub:K_tgt ⊆ c.φ.target:=hKt_th1.trans ((thickening_mono (by linarith) K₁).trans hthick)
 obtain ⟨g₁ε,g₂ε,δ,hδ0,hδ4,hwh1ε,hwh2ε,hg₁_bd,hg₂_bd,herr_d,herr_a,herr_u⟩ :=
   h_204 hr c hδ₀ hη hηcs hηsub hwh1 hwh2 hC₁ hC₂ hε0 hε4 hτ
 obtain ⟨s,hs_mem,hs_u_sm,hs_u,hs_d,hs_a,hu_ts,hd_ts,ha_ts,hd_eq,ha_eq⟩ :=
   h_196 hr hb hq c hK₁ hδ₀ hthick hη hηcs hηsub hη1
     hwh1.w_meas hwh1.w_lp hw_supp_pt hw_neg_pt hw_deg_pt hε0 hε4 hwh1ε hwh2ε hδ0 hδ4
 let S1:Set (E n):=thickening δ₀ K₁ ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0}
 have hS1_open:IsOpen S1:=isOpen_thickening.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
 have hS1_sub:K_tgt ∩ {y:E n | ⟪c.e,y⟫_ℝ < 0} ⊆ S1:=inter_subset_inter_left _ hKt_th1
 have hnorm_u:∀ J:Idx n,‖s.val.ofLp.1 J‖ ≤ Cu_tot*Bw :=
   h_201 c hK₁ hδ₀ hthick hwh1.w_meas hwh1.w_lp hε0 hδ0 hwh1ε.w_meas hs_u hu_ts hCpu0 hCpu
 have hdiff_u:∀ J:Idx n,‖(graphForm Ω q s - graphForm Ω q z) J‖ ≤
     Cu_tot*(τ + ∑ I:Idx n,(eLpNorm (fun y=>p91 c.e ε (w I) y - w I y) 2 volume).toReal) :=
   h_202 hr c hK₀_sub hK₁ hK₁_eq hδ₀ hthick hum_ae hum_out hwh1.w_meas hwh1.w_lp hε0 hδ0 hwh1ε.w_meas
     hs_u hu_ts herr_u hCpu0 hCpu
 have hnorm_d (L:Idx n):‖s.val.ofLp.2.ofLp.1 L‖ ≤ Cd_tot*Bg1:=by
   rw [Lp.norm_def,eLpNorm_congr_ae (hs_d L)]
   exact h_200 hr c hKt_comp hKt_sub hS1_open c.hβ_cd.continuousOn
     (fun x hx=>(c.hgood x hx).2.1) (fun L'=>ContDiff.sum fun i _=>contDiff_const.mul (smooth_B (hs_u_sm _).1 i))
     hd_ts hwh1ε.g_meas hwh1ε.g_lp (fun M y hy=>by simpa [h_158,bErr,neg_one_mul] using hd_eq M y hy)
     herr_d hCpd0 (fun L' M=>hCpd L' M hS1_sub) (fun M=>add_le_add (hg₁_bd M) le_rfl)
     (fun M=>by linarith [toReal_nonneg (a:=eLpNorm (g₁ M) 2 volume),mul_nonneg hC₁0 hBw0]) L
 have hnorm_a (K:Idx n):‖s.val.ofLp.2.ofLp.2 K‖ ≤ Ca_tot*Bg2:=by
   rw [Lp.norm_def,eLpNorm_congr_ae (hs_a K)]
   exact h_200 hr c hKt_comp hKt_sub hS1_open
     (Complex.conjCLE.contDiff.comp_contDiffOn c.hβ_cd).continuousOn
     (fun x hx=>map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _) |>.mpr (c.hgood x hx).2.1)
     (fun K'=>(Complex.conjCLE.contDiff.comp (slice_regular hs_u_sm K').div).neg)
     ha_ts hwh2ε.g_meas hwh2ε.g_lp (fun M y hy=>by simpa [h_159,bErr,one_mul,coDiv] using ha_eq M y hy)
     herr_a hCpa0 (fun K' M=>hCpa K' M hS1_sub) (fun M=>add_le_add (hg₂_bd M) le_rfl)
     (fun M=>by linarith [toReal_nonneg (a:=eLpNorm (g₂ M) 2 volume),mul_nonneg hC₂0 hBw0]) K
 exact ⟨s,hs_mem,h_203 s hnorm_u hnorm_d hnorm_a,hdiff_u⟩
theorem h_206 {r:E n → ℝ} (hr:Definer Ω r) (hb:Bornology.IsBounded Ω)
   {q:ℕ} (hq:1 ≤ q) {x₀:E n} (hx₀:x₀ ∈ frontier Ω) :
   ∃ U:Set (E n),IsOpen U ∧ x₀ ∈ U ∧
     ∀ {χ:E n → ℝ} (hχ:ContDiff ℝ ∞ χ),HasCompactSupport χ → tsupport χ ⊆ U →
       ∀ z₀:formDomain Ω q,p0 Ω q (p11 hr.openSet hb hχ hq z₀):=by
 obtain ⟨c,hx₀c⟩:=h_151 hr hx₀
 refine ⟨c.φ.source,c.φ.open_source,hx₀c,fun {χ} hχ hχcs hχsub z₀=>?_⟩
 let z:=p11 hr.openSet hb hχ hq z₀
 let K₀:Set (E n):=tsupport χ
 have hK₀:IsCompact K₀:=hχcs
 have hK₀_sub:K₀ ⊆ c.φ.source:=hχsub
 let K₁:Set (E n):=c.φ '' K₀
 have hK₁:IsCompact K₁:=hK₀.image_of_continuousOn (c.φ.continuousOn_toFun.mono hK₀_sub)
 have hK₁_sub:K₁ ⊆ c.φ.target:=by rintro _ ⟨x,hx,rfl⟩; exact c.φ.map_source (hK₀_sub hx)
 obtain ⟨δ₁,hδ₁,hthick₁⟩:=hK₁.exists_thickening_subset_open c.φ.open_target hK₁_sub
 let δ₀:ℝ:=δ₁ / 4
 have hδ₀:0 < δ₀:=div_pos hδ₁ (by norm_num)
 have hthick:thickening (4 * δ₀) K₁ ⊆ c.φ.target:=by
   have:4 * δ₀ = δ₁:=by dsimp [δ₀]; ring
   rwa [this]
 have hct3_sub:cthickening (3 * δ₀) K₁ ⊆ c.φ.target :=
   (cthickening_subset_thickening' (by positivity) (by linarith) K₁).trans hthick
 obtain ⟨η,hη,hηcs,_,hη1_ct,hηsub⟩:=h_131 hK₁.cthickening c.φ.open_target hct3_sub
 have hη1:∀ y ∈ thickening (3 * δ₀) K₁,η y=1:=fun y hy =>
   hη1_ct y (Metric.thickening_subset_cthickening _ _ hy)
 have hth3_tgt:thickening (3 * δ₀) K₁ ⊆ c.φ.target :=
   (Metric.thickening_subset_cthickening _ _).trans hct3_sub
 let um0 (J:Idx n):E n → ℂ:=(Lp.memLp (output Ω (graphForm Ω q z) J)).aestronglyMeasurable.mk _
 let dm0 (L:Idx n):E n → ℂ:=(Lp.memLp (output Ω z.val.ofLp.2.ofLp.1 L)).aestronglyMeasurable.mk _
 let am0 (K:Idx n):E n → ℂ:=(Lp.memLp (output Ω z.val.ofLp.2.ofLp.2 K)).aestronglyMeasurable.mk _
 let um (J:Idx n):E n → ℂ:=fun x=>if x ∈ K₀ ∧ J.card=q then um0 J x else 0
 let dm (L:Idx n):E n → ℂ:=fun x=>if x ∈ K₀ then dm0 L x else 0
 let am (K:Idx n):E n → ℂ:=fun x=>if x ∈ K₀ then am0 K x else 0
 have hum_ae (J:Idx n):(output Ω (graphForm Ω q z) J:E n → ℂ) =ᵐ[volume] um J:=by
   by_cases hJ:J.card=q
   · filter_upwards [(Lp.memLp (output Ω (graphForm Ω q z) J)).aestronglyMeasurable.ae_eq_mk,
       p45 hr.openSet hb hq hχ z₀ J] with x h1 h2
     by_cases hxK:x ∈ K₀
     · have hm:x ∈ K₀ ∧ J.card=q:=⟨hxK,hJ⟩
       simp only [um,if_pos hm]; exact h1
     · simp only [um,if_neg fun h:x ∈ K₀ ∧ J.card=q=>hxK h.1]; exact h2 hxK
   · have hz0:output Ω (graphForm Ω q z) J=0:=by
       change extendOne Ω (z.val.ofLp.1 J)=0
       have hd:z.val.ofLp.1 J=0:=z.property.1.1 J hJ
       rw [hd,map_zero]
     filter_upwards [Lp.coeFn_zero ℂ 2 (volume:Measure (E n))] with x hx
     rw [hz0]; simp only [um,if_neg fun h:x ∈ K₀ ∧ J.card=q=>hJ h.2]; rw [hx]; rfl
 have hdm_ae (L:Idx n):(output Ω z.val.ofLp.2.ofLp.1 L:E n → ℂ) =ᵐ[volume] dm L:=by
   filter_upwards [(Lp.memLp (output Ω z.val.ofLp.2.ofLp.1 L)).aestronglyMeasurable.ae_eq_mk,
     p46 hr.openSet hb hq hχ z₀ L] with x h1 h2
   by_cases hxK:x ∈ K₀
   · simp only [dm,if_pos hxK]; exact h1
   · simp only [dm,if_neg hxK]; exact h2 hxK
 have ham_ae (K:Idx n):(output Ω z.val.ofLp.2.ofLp.2 K:E n → ℂ) =ᵐ[volume] am K:=by
   filter_upwards [(Lp.memLp (output Ω z.val.ofLp.2.ofLp.2 K)).aestronglyMeasurable.ae_eq_mk,
     h_189 hr.openSet hb hq hχ z₀ K] with x h1 h2
   by_cases hxK:x ∈ K₀
   · simp only [am,if_pos hxK]; exact h1
   · simp only [am,if_neg hxK]; exact h2 hxK
 have hum_m (J:Idx n):Measurable (um J):=by
   by_cases hJ:J.card=q
   · have heq:um J=K₀.indicator (um0 J):=by funext x; by_cases hx:x ∈ K₀ <;> simp [um,hx,hJ]
     rw [heq]; exact ((Lp.memLp _).aestronglyMeasurable.stronglyMeasurable_mk.measurable).indicator hK₀.isClosed.measurableSet
   · have heq:um J=0:=by funext x; simp [um,hJ]
     rw [heq]; exact measurable_const
 have hdm_m (L:Idx n):Measurable (dm L):=by
   have heq:dm L=K₀.indicator (dm0 L):=by funext x; by_cases hx:x ∈ K₀ <;> simp [dm,hx]
   rw [heq]; exact ((Lp.memLp _).aestronglyMeasurable.stronglyMeasurable_mk.measurable).indicator hK₀.isClosed.measurableSet
 have ham_m (K:Idx n):Measurable (am K):=by
   have heq:am K=K₀.indicator (am0 K):=by funext x; by_cases hx:x ∈ K₀ <;> simp [am,hx]
   rw [heq]; exact ((Lp.memLp _).aestronglyMeasurable.stronglyMeasurable_mk.measurable).indicator hK₀.isClosed.measurableSet
 have hum_lp (J:Idx n):MemLp (um J) 2 volume:=(Lp.memLp _).ae_eq (hum_ae J)
 have hdm_lp (L:Idx n):MemLp (dm L) 2 volume:=(Lp.memLp _).ae_eq (hdm_ae L)
 have ham_lp (K:Idx n):MemLp (am K) 2 volume:=(Lp.memLp _).ae_eq (ham_ae K)
 let w:Form n:=h_157 c um
 let g₁:Form n:=h_158 c dm
 let g₂:Form n:=h_159 c am
 have hwh1:=h_175 hr c hη hηcs hηsub hth3_tgt hη1 hK₀ hK₀_sub
   hum_ae hum_m hum_lp (fun J=>evA fun x hx=>by simp [um,hx])
   hdm_ae hdm_m hdm_lp (fun L=>evA fun x hx=>by simp [dm,hx])
 have hwh2:=h_184 hr c hη hηcs hηsub hth3_tgt hη1 hK₀ hK₀_sub
   hum_ae hum_m hum_lp (fun J=>evA fun x hx=>by simp [um,hx])
   ham_ae ham_m ham_lp (fun K=>evA fun x hx=>by simp [am,hx])
 have hw_supp_pt (J:Idx n) (y:E n) (hy:y ∉ K₁):w J y=0:=by
   by_cases hyt:y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0
   · have hnx:c.φ.symm y ∉ K₀:=fun hm=>hy ⟨c.φ.symm y,hm,c.φ.right_inv hyt.1⟩
     have hu0:(fun I=>um I (c.φ.symm y))=0:=by funext I; simp [um,hnx]
     simp [w,h_157,hyt,hu0,h_142]
   · simp [w,h_157,hyt]
 have hw_neg_pt (J:Idx n) (y:E n) (hy:0 ≤ ⟪c.e,y⟫_ℝ):w J y=0:=by
   simp [w,h_157,not_lt.mpr hy]
 have hw_deg_pt (J:Idx n) (hJ:J.card ≠ q):w J=0:=by
   funext y
   by_cases hyt:y ∈ c.φ.target ∧ ⟪c.e,y⟫_ℝ < 0
   · simp only [w,h_157,if_pos hyt]
     exact p68 (c.v (c.φ.symm y)) (a:=fun I=>um I (c.φ.symm y))
       (fun I hI=>by simp [um,hI]) J hJ
   · simp [w,h_157,hyt]
 obtain ⟨C₁,hC₁0,hC₁⟩:=h_126 c.e (P1 c) (n+n) (h_148 c.he) (A1 c η) (B1 c η)
   (h_167 c hη hηcs hηsub) (h_168 hr.smooth c hη hηcs hηsub)
 obtain ⟨C₂,hC₂0,hC₂⟩:=h_126 c.e (P2 c) (n+n) (h_148 c.he) (A2 c η) (B2 c η)
   (h_169 c hη hηcs hηsub) (h_170 hr.smooth c hη hηcs hηsub)
 let K_tgt:Set (E n):=cthickening (3 * δ₀ / 4) K₁
 have hKt_comp:IsCompact K_tgt:=hK₁.cthickening
 have hKt_sub:K_tgt ⊆ c.φ.target :=
   (cthickening_subset_thickening' hδ₀ (by linarith) K₁).trans
     ((thickening_mono (by linarith) K₁).trans hthick)
 choose Cpu hCpu0 hCpu using fun J I=>h_190 hr c hKt_comp hKt_sub (h_147 c.hv_cd J I).continuousOn
 choose Cpd hCpd0 hCpd using fun L M=>h_190 hr c hKt_comp hKt_sub
   (c.hβ_cd.continuousOn.mul (h_147 c.hv_cd L M).continuousOn)
 choose Cpa hCpa0 hCpa using fun K M=>h_190 hr c hKt_comp hKt_sub
   ((Complex.conjCLE.contDiff.comp_contDiffOn c.hβ_cd).continuousOn.mul (h_147 c.hv_cd K M).continuousOn)
 let Cu_tot:ℝ:=∑ J:Idx n,∑ I:Idx n,Cpu J I
 let εSeq:ℕ → ℝ:=fun m=>δ₀ / (4*(m+2:ℝ))
 have hε_pos (m:ℕ):0 < εSeq m:=div_pos hδ₀ (by positivity)
 have hε_lt (m:ℕ):εSeq m < δ₀ / 4:=by
   unfold εSeq; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
   have:(1:ℝ) < (m+2:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) m]
   nlinarith
 have hε_tendsto:Tendsto εSeq atTop (𝓝[>] 0):=by
   refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (evA hε_pos)
   have h1:Tendsto (fun m:ℕ=>(4*((m:ℝ)+2))) atTop atTop :=
     (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
   simpa [εSeq,div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
 have hstep (m:ℕ):=h_205 hr hb hq c hK₀_sub hK₁ rfl hδ₀ hthick hη hηcs hηsub hη1
   hum_ae (fun J x hx=>by simp [um,hx]) hwh1 hwh2 hw_supp_pt hw_neg_pt hw_deg_pt
   hC₁0 hC₂0 hC₁ hC₂ hCpu0 hCpd0 hCpa0 hCpu hCpd hCpa (hε_pos m) (hε_lt m) (by positivity:(0:ℝ) < 1 / (m+1:ℝ))
 choose s hs_mem hs_norm hs_diff using hstep
 refine p0.of_seq hs_mem hs_norm ?_
 rw [tendsto_iff_norm_sub_tendsto_zero]
 have hsq:Tendsto (fun m=>‖graphForm Ω q (s m) - graphForm Ω q z‖ ^ 2) atTop (𝓝 0):=by
   simp_rw [PiLp.norm_sq_eq_of_L2]
   have hinv:Tendsto (fun m:ℕ=>(1:ℝ) / ((m:ℝ)+1)) atTop (𝓝 0):=by
     simpa [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
   have htan_t (I:Idx n):Tendsto (fun m:ℕ=>(eLpNorm (fun y=>p91 c.e (εSeq m) (w I) y - w I y) 2 volume).toReal) atTop (𝓝 0):=by
     have ht:=(p28 (p90 c.e) (hwh1.w_meas I) (hwh1.w_lp I)).comp hε_tendsto
     simpa [Function.comp_def,p91] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
   have hsum_t:Tendsto (fun m:ℕ=>(Cu_tot*(1 / ((m:ℝ)+1) +
       ∑ I:Idx n,(eLpNorm (fun y=>p91 c.e (εSeq m) (w I) y - w I y) 2 volume).toReal)) ^ 2) atTop (𝓝 0):=by
     have h1:Tendsto (fun m:ℕ=>∑ I:Idx n,(eLpNorm (fun y=>p91 c.e (εSeq m) (w I) y - w I y) 2 volume).toReal) atTop (𝓝 0):=by
       simpa using tendsto_finsetSum (Finset.univ:Finset (Idx n)) fun I _=>htan_t I
     simpa using ((hinv.add h1).const_mul Cu_tot).pow 2
   have hJ (J:Idx n):Tendsto (fun m=>‖(graphForm Ω q (s m) - graphForm Ω q z) J‖ ^ 2) atTop (𝓝 0) :=
     squeeze_zero (fun _=>sq_nonneg _) (fun m=>pow_le_pow_left₀ (nNN _) (hs_diff m J) 2) hsum_t
   simpa using tendsto_finsetSum (Finset.univ:Finset (Idx n)) fun J _=>hJ J
 have hsqrt:Tendsto (fun m => √(‖graphForm Ω q (s m) - graphForm Ω q z‖ ^ 2)) atTop (𝓝 √0) :=
   (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.comp hsq
 have hsq_eq:∀ m, √(‖graphForm Ω q (s m) - graphForm Ω q z‖ ^ 2)=‖graphForm Ω q (s m) - graphForm Ω q z‖ :=
   fun m=>Real.sqrt_sq (nNN _)
 simpa [hsq_eq] using hsqrt
end BoundaryApprox

section SmoothDensityMain
open Filter
open scoped Topology Classical
theorem h_207 {r:E n → ℝ} (hr:Definer Ω r)
   (hb:Bornology.IsBounded Ω) {q:ℕ} (hq:1 ≤ q):BoundedApproximation Ω q:=by
 have hcover (x:E n) (hx:x ∈ closure Ω) :
     ∃ U:Set (E n),IsOpen U ∧ x ∈ U ∧
       ∀ {χ:E n → ℝ} (hχ:ContDiff ℝ ∞ χ),HasCompactSupport χ → tsupport χ ⊆ U →
         ∀ z₀:formDomain Ω q,p0 Ω q (p11 hr.openSet hb hχ hq z₀):=by
   by_cases hΩ:x ∈ Ω
   · exact ⟨Ω,hr.openSet,hΩ,fun hχ hcs hsub z₀=>p47 hr hb hq hχ hcs hsub z₀⟩
   · have hfr:x ∈ frontier Ω:=⟨hx,by rwa [hr.openSet.interior_eq]⟩
     exact h_206 hr hb hq hfr
 have hball (x:E n) (hx:x ∈ closure Ω) :
     ∃ (ρ:ℝ) (hρ:0 < ρ) (b:ContDiffBump x),b.rIn = ρ ∧ b.rOut=2 * ρ ∧
       ∀ {χ:E n → ℝ} (hχ:ContDiff ℝ ∞ χ),HasCompactSupport χ → tsupport χ ⊆ closedBall x (2 * ρ) →
         ∀ z₀:formDomain Ω q,p0 Ω q (p11 hr.openSet hb hχ hq z₀):=by
   obtain ⟨U,hUo,hxU,hU⟩:=hcover x hx
   obtain ⟨ε,hε,hsub⟩:=Metric.isOpen_iff.mp hUo x hxU
   refine ⟨ε / 3,by linarith,⟨ε / 3,2*(ε / 3),by linarith,by linarith⟩,rfl,rfl,
     fun hχ hcs hts z₀=>hU hχ hcs (hts.trans fun y hy=>hsub (lt_of_le_of_lt (mem_closedBall.mp hy) (by linarith))) z₀⟩
 have hsub_cov:closure Ω ⊆ ⋃ x:{x:E n // x ∈ closure Ω},Metric.ball x.1 (hball x.1 x.2).choose:=by
   intro x hx
   exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hball x hx).choose_spec.choose⟩
 obtain ⟨S,hS⟩:=hb.isCompact_closure.elim_finite_subcover
   (fun x:{x:E n // x ∈ closure Ω}=>Metric.ball x.1 (hball x.1 x.2).choose)
   (fun _=>Metric.isOpen_ball) hsub_cov
 let ψ:{x:E n // x ∈ closure Ω} → E n → ℝ:=fun x=>(hball x.1 x.2).choose_spec.choose_spec.choose
 have hψ_cd (x:{x:E n // x ∈ closure Ω}):ContDiff ℝ ∞ (ψ x):=(hball x.1 x.2).choose_spec.choose_spec.choose.contDiff
 have hψ_nn (x:{x:E n // x ∈ closure Ω}) (y:E n):0 ≤ ψ x y :=
   (hball x.1 x.2).choose_spec.choose_spec.choose.nonneg
 let sumF:E n → ℝ:=fun y=>∑ x ∈ S,ψ x y
 have hsum_cd:ContDiff ℝ ∞ sumF:=ContDiff.sum fun x _=>hψ_cd x
 let V:Set (E n):={y:E n | 0 < sumF y}
 have hV_open:IsOpen V:=isOpen_lt continuous_const hsum_cd.continuous
 have hcl_V:closure Ω ⊆ V:=by
   intro y hy
   obtain ⟨x,hxS,hyb⟩:=Set.mem_iUnion₂.mp (hS hy)
   have h1:ψ x y=1:=by
     have hrIn:(hball x.1 x.2).choose_spec.choose_spec.choose.rIn=(hball x.1 x.2).choose :=
       (hball x.1 x.2).choose_spec.choose_spec.choose_spec.1
     exact (hball x.1 x.2).choose_spec.choose_spec.choose.one_of_mem_closedBall (hrIn.symm ▸ Metric.ball_subset_closedBall hyb)
   have hle:1 ≤ sumF y:=h1 ▸ single_le_sum (fun x' _=>hψ_nn x' y) hxS
   change 0 < sumF y
   linarith
 obtain ⟨θ,hθ_cd,hθ_cs,_,hθ1,hθ_sub⟩:=h_131 hb.isCompact_closure hV_open hcl_V
 let χ:{x:E n // x ∈ closure Ω} → E n → ℝ:=fun x y=>if y ∈ V then θ y*(ψ x y / sumF y) else 0
 have hχ_cd (x:{x:E n // x ∈ closure Ω}):ContDiff ℝ ∞ (χ x):=by
   rw [contDiff_iff_contDiffAt]
   intro y
   by_cases hy:y ∈ V
   · have hev:χ x =ᶠ[𝓝 y] fun z=>θ z*(ψ x z / sumF z):=by
       filter_upwards [hV_open.mem_nhds hy] with z hz; simp [χ,hz]
     exact (hθ_cd.contDiffAt.mul ((hψ_cd x).contDiffAt.div hsum_cd.contDiffAt (ne_of_gt hy))).congr_of_eventuallyEq hev
   · have hnot:y ∉ tsupport θ:=fun hm=>hy (hθ_sub hm)
     have hev:χ x =ᶠ[𝓝 y] 0:=by
       filter_upwards [(icT θ).isOpen_compl.mem_nhds hnot] with z hz
       simp [χ,zNT hz]
     exact contDiffAt_const.congr_of_eventuallyEq hev
 have hχ_ts (x:{x:E n // x ∈ closure Ω}) :
     tsupport (χ x) ⊆ closedBall x.1 (2*(hball x.1 x.2).choose):=by
   refine closure_minimal ?_ Metric.isClosed_closedBall
   intro y hy
   by_contra hnot
   apply hy
   have h0:ψ x y=0:=by
     have hrOut:(hball x.1 x.2).choose_spec.choose_spec.choose.rOut=2*(hball x.1 x.2).choose :=
       (hball x.1 x.2).choose_spec.choose_spec.choose_spec.2.1
     exact (hball x.1 x.2).choose_spec.choose_spec.choose.zero_of_le_dist (by rw [hrOut]; exact le_of_not_ge (by rwa [mem_closedBall] at hnot))
   simp [χ,h0]
 have hχ_cs (x:{x:E n // x ∈ closure Ω}):HasCompactSupport (χ x) :=
   (isCompact_closedBall _ _).of_isClosed_subset (icT _) (hχ_ts x)
 have hsum1:∀ y ∈ Ω,∑ x ∈ S,χ x y=1:=by
   intro y hy
   have hycl:y ∈ closure Ω:=subset_closure hy
   have hyV:y ∈ V:=hcl_V hycl
   have hsum_ne:sumF y ≠ 0:=ne_of_gt hyV
   simp only [χ,if_pos hyV,hθ1 y hycl,one_mul,← Finset.sum_div]
   exact div_self hsum_ne
 intro z
 rw [← p12 hr.openSet hb S hχ_cd hsum1 hq z]
 exact p0.sum S fun x _ =>
   (hball x.1 x.2).choose_spec.choose_spec.choose_spec.2.2 (hχ_cd x) (hχ_cs x) (hχ_ts x) z
theorem smoothDensity (hb:Bornology.IsBounded Ω) (hp:pseudoconvex Ω) {q:ℕ} (hq:1 ≤ q) :
   SmoothDensity Ω q:=by
 obtain ⟨r,hr⟩:=global_definer hp
 exact smoothDensity_of_bounded hr.openSet (h_207 hr hb hq)
end SmoothDensityMain

end Coordinate
end Hormander
end
theorem OMA.solution : OMA.R_arxiv_2504_03562_R1_H2_R2.H1 :=
 Hormander.from_density fun _ _ _ _ _ hb hp _ hq _ => Hormander.smoothDensity hb hp hq
