import OMAStatements.S_mo_134596
import Mathlib

open AlgebraicGeometry.Spec renaming map → spm, map_comp → spC, map_surjective → spS, map_injective → spI
open Algebra renaming smul_def → smD
open Ideal.Quotient renaming mk → qmk
open CommRingCat renaming ofHom_comp → ofC
open AddMonoidAlgebra renaming induction_linear → indA, mapDomain_single → domS
open Submodule.Quotient renaming mk_eq_zero → qz
open OMA.S_mo_134596 renaming FormallySmooth → fs
open Ideal renaming map_eq_bot_iff_le_ker → mKer
open TensorProduct renaming tmul_zero → tz, zero_tmul → zt
open _root_ renaming CommRing → CR, map_add → mA, map_zero → m0, add_zero → a0, congrArg → cg,
  if_neg → ifN, zero_add → zA, exists_between → eB, if_pos → iP, le_rfl → lr, algebraMap → am,
  map_pow → mP, lt_or_ge → ltG, max_lt → mxL, add_assoc → aa, map_one → m1,
  max_lt_iff → maxL, lt_min_iff → minL, zero_mul → zm, mul_comm → mc, AddMonoidAlgebra → AM

/-!
# Formal smoothness fails to descend along formally smooth fpqc morphisms

Source: https://mathoverflow.net/questions/134596
Formal statement by @Toolbloxindex. Disproof by @Cameron-Lyons.

Use monomial quotients A and B over a two-element field. The exponents in P
are nonnegative rational step functions. Those in Q can oscillate as they
approach a rational cut from below. A linear map into the reals records
oscillation in a way that forces irrational values at every later point.

Kill a monomial if its exponent reaches 1 arbitrarily close to a cut from
the left and stays positive from there on. In Q such an exponent splits
into two killed exponents by alternating intervals. In P the constant
exponent 1 is killed and cannot split. This gives the lifting properties
upstairs and the obstructed lift downstairs.

For flatness, group the terms of a tensor by degree modulo differences
of P. Within one degree all terms admit a common lower exponent. The
trimming lemma clears the resulting coefficient by passing to a still
lower exponent. We use the same decomposition in degree zero to check
faithfulness. All affine lifting squares are treated in the final section.
-/
open Function renaming Injective → inj, Surjective → onto
open CommRingCat renaming ofHom → asH
open Set renaming range → rng
open RingHom renaming comp_apply → rC, ker → kr
open Ideal.Quotient renaming mk_surjective → qO
open Subtype renaming ext → sE
open Pi renaming add_apply → aAt

noncomputable section
namespace SmoothDescent

section
open AlgebraicGeometry CategoryTheory OMA.S_mo_134596
open scoped Classical
universe u

section

/-! ## The linear map that detects a left singularity -/

def LeftG {α : Type*} (v : ℚ → α) : Prop :=
  ∀ x : ℚ, ∃ b : ℚ, b < x ∧ ∃ c, ∀ t, b < t → t < x → v t = c

def RightG {α : Type*} (v : ℚ → α) : Prop :=
  ∀ x : ℚ, ∃ b : ℚ, x < b ∧ ∀ t, x ≤ t → t < b → v t = v x

lemma LeftG.comp₂ {α β γ : Type*} {v : ℚ → α} {w : ℚ → β}
    (hv : LeftG v) (hw : LeftG w) (f : α → β → γ) :
    LeftG (λ t ↦ f (v t) (w t)) := λ x ↦ by
  obtain ⟨a,ha,c,hc⟩ := hv x
  obtain ⟨b,hb,d,hd⟩ := hw x
  exact ⟨max a b, mxL ha hb, f c d, λ t ht h ↦ by
    dsimp only
    rw [hc t (maxL.1 ht).1 h, hd t (maxL.1 ht).2 h]⟩

lemma RightG.comp₂ {α β γ : Type*} {v : ℚ → α} {w : ℚ → β}
    (hv : RightG v) (hw : RightG w) (f : α → β → γ) :
    RightG (λ t ↦ f (v t) (w t)) := λ x ↦ by
  obtain ⟨a,ha,hc⟩ := hv x
  obtain ⟨b,hb,hd⟩ := hw x
  exact ⟨min a b, lt_min ha hb, λ t ht h ↦ by
    dsimp only
    rw [hc t ht (minL.1 h).1, hd t ht (minL.1 h).2]⟩

def regular : Submodule ℚ (ℚ → ℚ) where
  carrier := {v | LeftG v}
  zero_mem' := λ x ↦ ⟨x-1, by linarith, 0, λ _ _ _ ↦ rfl⟩
  add_mem' := λ {_ _} hv hw ↦ LeftG.comp₂ hv hw (· + ·)
  smul_mem' := λ c _ hv ↦ LeftG.comp₂ hv hv (λ a _ ↦ c * a)

abbrev TagSpace := ℚ × ((ℚ → ℚ) ⧸ regular)

open Cardinal in
lemma tagSpace_embedding : ∃ l : TagSpace →ₗ[ℚ] ℝ, inj l := by
  apply rank_le_iff_exists_linearMap.mp
  rw [Real.rank_rat_real]
  refine (rank_le_card ℚ _).trans ?_
  unfold TagSpace
  rw [mk_prod, lift_id, lift_id, mk_eq_aleph0 ℚ]
  apply mul_le_of_le aleph0_le_continuum aleph0_le_continuum
  refine (mk_le_of_surjective regular.mkQ_surjective).trans ?_
  rw [mk_arrow, lift_id, mk_eq_aleph0 ℚ, aleph0_power_aleph0]

def code : TagSpace →ₗ[ℚ] ℝ := tagSpace_embedding.choose

lemma code_inj : inj code := tagSpace_embedding.choose_spec

def tag (v : ℚ → ℚ) : ℝ := code (0, regular.mkQ v) / code (1, 0)

lemma tag_add (v w : ℚ → ℚ) : tag (v+w) = tag v + tag w := by
  unfold tag
  rw [mA, ← add_div, ← mA code]
  simp only [Prod.mk_add_mk, a0]

lemma tag_smul (a : ℚ) (v : ℚ → ℚ) : tag (a • v) = (a : ℝ) * tag v := by
  unfold tag
  rw [map_smul, ← mul_div_assoc]
  have h : ((0, a • regular.mkQ v) : TagSpace) = a • (0, regular.mkQ v) := by simp
  rw [h, map_smul, Rat.smul_def]

lemma tag_zero {v : ℚ → ℚ} (h : LeftG v) : tag v = 0 := by
  have e : regular.mkQ v = 0 := (qz regular).2 h
  unfold tag
  rw [e]
  change code 0 / _ = 0
  rw [m0, zero_div]

lemma tag_rat {v : ℚ → ℚ} {a : ℚ} (h : tag v = (a : ℝ)) : LeftG v := by
  have hn : code (1, 0) ≠ 0 := λ hz ↦ by
    have hh := cg Prod.fst (code_inj (hz.trans (m0 code).symm))
    exact one_ne_zero (show (1:ℚ) = 0 from hh)
  have hh := (div_eq_iff hn).1 h
  rw [← Rat.smul_def, ← map_smul] at hh
  have he := cg Prod.snd (code_inj hh)
  change v ∈ regular
  apply (qz regular).mp
  simpa [Submodule.mkQ_apply] using he

def cut (v : ℚ → ℚ) (x t : ℚ) : ℚ := if t < x then v t else 0

lemma left_cut {v : ℚ → ℚ} (h : LeftG v) (x : ℚ) : LeftG (cut v x) := λ y ↦ by
  by_cases hy : y ≤ x
  · obtain ⟨b,hb,c,hc⟩ := h y
    exact ⟨b,hb,c,λ t ht hty ↦ by rw [cut, iP (hty.trans_le hy), hc t ht hty]⟩
  · exact ⟨x,lt_of_not_ge hy,0,λ t ht _ ↦ by rw [cut, ifN (not_lt.2 ht.le)]⟩

def mark (v : ℚ → ℚ) (t : ℚ) : ℝ := (v t : ℝ) + tag (cut v t)

lemma mark_add (v w : ℚ → ℚ) : mark (v+w) = mark v + mark w := by
  ext t
  have hh : cut (v+w) t = cut v t + cut w t := by
    ext y
    simp only [cut,aAt]
    split <;> simp
  simp only [mark, hh, tag_add, aAt, Rat.cast_add]
  ring

lemma mark_smul (a : ℚ) (v : ℚ → ℚ) :
    mark (a • v) = λ t ↦ (a : ℝ) * mark v t := by
  ext t
  have hh : cut (a • v) t = a • cut v t := by
    ext y
    simp only [cut,Pi.smul_apply]
    split <;> simp
  simp only [mark, hh, tag_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_add]

lemma mark_reg {v : ℚ → ℚ} (h : LeftG v) (t : ℚ) :
    mark v t = (v t : ℝ) := by
  rw [mark, tag_zero (left_cut h t), a0]

lemma mark_prev {v : ℚ → ℚ} {x : ℚ} {a : ℚ} (h : mark v x = (a : ℝ)) :
    ∀ t, t < x → mark v t = (v t : ℝ) := by
  have hcut : LeftG (cut v x) := by
    apply tag_rat (a := a-v x)
    rw [Rat.cast_sub]
    exact eq_sub_of_add_eq' h
  intro t ht
  have he : cut (cut v x) t = cut v t := by
    ext s
    by_cases hs : s < t
    · simp [cut, hs, hs.trans ht]
    · simp [cut, hs]
  rw [mark, ← he, tag_zero (left_cut hcut t), a0]

lemma mark_left {v : ℚ → ℚ} {x a : ℚ} (h : mark v x = (a : ℝ)) :
    ∃ b : ℚ, b < x ∧ ∃ c, ∀ t, b < t → t < x → mark v t = c := by
  have hcut : LeftG (cut v x) := by
    apply tag_rat (a := a-v x)
    rw [Rat.cast_sub]
    exact eq_sub_of_add_eq' h
  obtain ⟨b,hb,c,hc⟩ := hcut x
  exact ⟨b,hb,c,λ t ht htx ↦ by
    rw [mark_prev h t htx, ← hc t ht htx, cut, iP htx]⟩

abbrev Path := ℚ → ℝ

lemma range₂ {v w : Path} (hv : (rng v).Finite) (hw : (rng w).Finite)
    (f : ℝ → ℝ → ℝ) : (rng λ t ↦ f (v t) (w t)).Finite :=
  (hv.image2 f hw).subset (by rintro _ ⟨t,rfl⟩; exact ⟨_,⟨t,rfl⟩,_,⟨t,rfl⟩,rfl⟩)

structure Step (p : Path) : Prop where
  left : LeftG p
  right : RightG p
  fin : (rng p).Finite
  rat : ∀ t, ∃ r : ℚ, p t = (r : ℝ)

structure Wide (q : Path) : Prop where
  right : RightG q
  fin : (rng q).Finite
  marked : ∃ v, q = mark v

lemma Step.wide {f : Path} (h : Step f) : Wide f := by
  choose v hv using h.rat
  have hl : LeftG v := λ x ↦ by
    obtain ⟨b,hb,c,hc⟩ := h.left x
    obtain ⟨s,hbs,hsx⟩ := eB hb
    refine ⟨b,hb,v s,λ t ht htx ↦ ?_⟩
    apply (Rat.cast_inj (α := ℝ)).mp
    rw [← hv, ← hv, hc t ht htx, hc s hbs hsx]
  exact ⟨h.right,h.fin,v,funext λ t ↦ (hv t).trans (mark_reg hl t).symm⟩

lemma Step.const {c : ℝ} (h : ∃ a : ℚ, c = (a : ℝ)) : Step (λ _ ↦ c) :=
  ⟨λ x ↦ ⟨x-1,by linarith,c,λ _ _ _ ↦ rfl⟩,
   λ x ↦ ⟨x+1,by linarith,λ _ _ _ ↦ rfl⟩,
   (Set.finite_singleton c).subset (by rintro _ ⟨_, rfl⟩; rfl),
   λ _ ↦ h⟩

lemma Step.zero : Step 0 := Step.const (c:=0) ⟨0, by simp⟩
lemma Step.one : Step 1 := Step.const (c:=1) ⟨1, by simp⟩

variable {p q : Path}

lemma Step.apply₂ (hp : Step p) (hq : Step q) (f : ℝ → ℝ → ℝ)
    (hf : ∀ a b : ℚ, ∃ c : ℚ, f a b = (c : ℝ)) : Step (λ t ↦ f (p t) (q t)) := by
  refine ⟨hp.left.comp₂ hq.left f, hp.right.comp₂ hq.right f, range₂ hp.fin hq.fin f, ?_⟩
  intro t
  obtain ⟨a,ha⟩ := hp.rat t
  obtain ⟨b,hb⟩ := hq.rat t
  rw [ha,hb]
  exact hf a b

lemma Step.add (hp : Step p) (hq : Step q) : Step (p+q) :=
  hp.apply₂ hq (·+·) (λ a b ↦ ⟨a+b, by simp⟩)

lemma Step.sub (hp : Step p) (hq : Step q) : Step (p-q) :=
  hp.apply₂ hq (·-·) (λ a b ↦ ⟨a-b, by simp⟩)

lemma Step.supremum (hp : Step p) (hq : Step q) : Step (p ⊔ q) :=
  hp.apply₂ hq (λ a b ↦ Max.max a b) (λ a b ↦ ⟨Max.max a b, by simp⟩)

lemma Wide.add (hp : Wide p) (hq : Wide q) : Wide (p+q) := by
  obtain ⟨v,rfl⟩ := hp.marked
  obtain ⟨w,rfl⟩ := hq.marked
  exact ⟨hp.right.comp₂ hq.right (·+·),range₂ hp.fin hq.fin (·+·),v+w,(mark_add v w).symm⟩

lemma Wide.smul (hq : Wide q) (a : ℚ) :
    Wide (λ t ↦ (a : ℝ)*q t) := by
  obtain ⟨v,rfl⟩ := hq.marked
  exact ⟨hq.right.comp₂ hq.right (λ x _ ↦ a*x),
    range₂ hq.fin hq.fin (λ x _ ↦ a*x),a • v,(mark_smul a v).symm⟩

lemma Wide.sub (hp : Wide p) (hq : Wide q) : Wide (p-q) := by
  have h := hp.add (hq.smul (-1))
  simpa [sub_eq_add_neg, Pi.neg_def] using h

lemma Step.splice (hp : Step p) (hq : Step q) (x : ℚ) :
    Step (λ t ↦ if t < x then p t else q t) := by
  constructor
  · intro y
    by_cases h : y ≤ x
    · obtain ⟨b,hb,c,hc⟩ := hp.left y
      exact ⟨b,hb,c,λ t ht hty ↦ (iP (hty.trans_le h)).trans (hc t ht hty)⟩
    · obtain ⟨b,hb,c,hc⟩ := hq.left y
      exact ⟨max b x,mxL hb (not_le.1 h),c,λ t ht hty ↦
        (ifN (not_lt.2 ((maxL.1 ht).2.le))).trans (hc t (maxL.1 ht).1 hty)⟩
  · intro y
    by_cases h : y < x
    · obtain ⟨b,hb,hc⟩ := hp.right y
      refine ⟨min b x,lt_min hb h,λ t ht hty ↦ ?_⟩
      simp only [iP (minL.1 hty).2,iP h,hc t ht (minL.1 hty).1]
    · obtain ⟨b,hb,hc⟩ := hq.right y
      exact ⟨b,hb,λ t ht hty ↦ by
        simp only [ifN (not_lt.2 ((not_lt.1 h).trans ht)), ifN h, hc t ht hty]⟩
  · apply (hp.fin.union hq.fin).subset
    rintro _ ⟨t,rfl⟩
    dsimp only
    split
    · exact .inl ⟨t,rfl⟩
    · exact .inr ⟨t,rfl⟩
  · intro t
    split
    · exact hp.rat t
    · exact hq.rat t

def Peak (q : Path) (x : ℚ) : Prop :=
  (∀ b : ℚ, b < x → ∃ t : ℚ, b < t ∧ t < x ∧ 1 ≤ q t) ∧
    ∀ t : ℚ, x ≤ t → 0 < q t

def Bad (q : Path) : Prop := ∃ x, Peak q x

lemma Bad.mono {q p : Path} (h : Bad q) (hp : q ≤ p) : Bad p := by
  obtain ⟨x,hx,hx'⟩ := h
  refine ⟨x,λ b hb ↦ ?_,λ t ht ↦ (hx' t ht).trans_le (hp t)⟩
  obtain ⟨t,ht,h',hn⟩ := hx b hb
  exact ⟨t,ht,h',hn.trans (hp t)⟩

lemma one_bad : Bad 1 := by
  refine ⟨0,λ b hb ↦ ?_,λ t _ ↦ one_pos⟩
  obtain ⟨t,ht,h'⟩ := eB hb
  exact ⟨t,ht,h',lr⟩

lemma peak_overlap (hp : Step p) (hq : Step q)
    {x y : ℚ} (px : Peak p x) (qy : Peak q y) (hxy : x ≤ y) :
    ∃ t, 1 < p t + q t := by
  rcases hxy.eq_or_lt with rfl|hlt
  · obtain ⟨b,hb,c,hc⟩ := hp.left x
    obtain ⟨d,hd,e,he⟩ := hq.left x
    obtain ⟨u,hu,hux,hu'⟩ := px.1 b hb
    obtain ⟨v,hv,hvx,hv'⟩ := qy.1 d hd
    obtain ⟨t,ht,htx⟩ := eB (mxL hb hd)
    rw [hc u hu hux] at hu'
    rw [he v hv hvx] at hv'
    exact ⟨t, by rw [hc t (maxL.1 ht).1 htx,he t (maxL.1 ht).2 htx]; linarith⟩
  · obtain ⟨t,ht,_,hh⟩ := qy.1 x hlt
    exact ⟨t,by linarith [px.2 t ht.le]⟩

lemma cannot_split_one (hp : Step p) (hq : Step q)
    (bp : Bad p) (bq : Bad q) : p + q ≠ 1 := by
  obtain ⟨x,hx⟩ := bp
  obtain ⟨y,hy⟩ := bq
  intro he
  rcases le_total x y with h|h
  · obtain ⟨t,ht⟩ := peak_overlap hp hq hx hy h
    exact (ne_of_lt ht) (congrFun he.symm t)
  · obtain ⟨t,ht⟩ := peak_overlap hq hp hy hx h
    rw [add_comm] at he
    exact (ne_of_lt ht) (congrFun he.symm t)

lemma tiny (hf : (rng q).Finite) :
    ∃ e : ℝ, 0 < e ∧ ∀ t, 0 < q t → e ≤ q t := by
  let S := insert (1:ℝ) (rng q ∩ Set.Ioi (0:ℝ))
  have hS : S.Finite := (hf.inter_of_left _).insert _
  obtain ⟨e,he,hem⟩ := Set.exists_min_image S id hS ⟨1,Set.mem_insert _ _⟩
  refine ⟨e,?_,λ t ht ↦ hem (q t) (Set.mem_insert_of_mem _ ⟨⟨t,rfl⟩,ht⟩)⟩
  rcases he with he|he
  · rw [he]
    exact one_pos
  · exact he.2

/-- A peak of a sum has a positive left neighborhood if the second term has no peak. -/
lemma pre_trim (hp : Step p) (hq : Wide q) (hq0 : 0 ≤ q) (hn : ¬Bad q)
    {x : ℚ} (hs : Peak (p+q) x) :
    ∃ b : ℚ, b < x ∧ ∀ t, b < t → 0 < p t + q t := by
  obtain ⟨b,hb,c,hc⟩ := hp.left x
  obtain ⟨v,rfl⟩ := hq.marked
  by_cases h : ∃ a : ℚ, mark v x = (a : ℝ)
  · obtain ⟨a,ha⟩ := h
    obtain ⟨d,hd,e,he⟩ := mark_left ha
    obtain ⟨s,hsb,hsx,hss⟩ := hs.1 _ (mxL hb hd)
    rw [aAt,hc s (maxL.1 hsb).1 hsx,he s (maxL.1 hsb).2 hsx] at hss
    refine ⟨max b d,mxL hb hd,λ t ht ↦ ?_⟩
    rcases ltG t x with htx|htx
    · rw [hc t (maxL.1 ht).1 htx, he t (maxL.1 ht).2 htx]
      exact zero_lt_one.trans_le hss
    · exact hs.2 t htx
  · have hpos : ∀ t, x ≤ t → mark v t ≠ 0 := λ t hxt h0 ↦ by
      rcases hxt.eq_or_lt with rfl|hxt
      · exact h ⟨0,by simpa using h0⟩
      · exact h ⟨v x,mark_prev (a:=0) (by simpa using h0) _ hxt⟩
    have hfail : ¬∀ d : ℚ, d < x → ∃ t : ℚ, d < t ∧ t < x ∧ 1 ≤ mark v t :=
      λ hpeak ↦ hn ⟨x,hpeak,λ t ht ↦ lt_of_le_of_ne (hq0 t) (hpos t ht).symm⟩
    push Not at hfail
    obtain ⟨d,hd,he⟩ := hfail
    obtain ⟨s,hsb,hsx,hss⟩ := hs.1 _ (mxL hb hd)
    rw [aAt,hc s (maxL.1 hsb).1 hsx] at hss
    have hcs : 0 < c := by linarith [he s (maxL.1 hsb).2 hsx]
    refine ⟨b,hb,λ t ht ↦ ?_⟩
    rcases ltG t x with htx|htx
    · rw [hc t ht htx]
      exact add_pos_of_pos_of_nonneg hcs (hq0 t)
    · exact hs.2 t htx

lemma trim (hp : Step p) (hp0 : 0 ≤ p) (hq : Wide q) (hq0 : 0 ≤ q)
    (hn : ¬Bad q) (hs : Bad (p+q)) :
    ∃ r : Path, Step r ∧ 0 ≤ r ∧ r ≤ q ∧ Bad (p+r) := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨b,hb,hpos⟩ := pre_trim hp hq hq0 hn hx
  obtain ⟨t,hbt,_,hh⟩ := hx.1 b hb
  rw [aAt] at hh
  obtain ⟨u₀,hu₀,h₀⟩ := hp.right t
  obtain ⟨u₁,hu₁,h₁⟩ := hq.right t
  let u := min u₀ u₁
  have htu : t < u := lt_min hu₀ hu₁
  obtain ⟨e,he,he'⟩ := tiny hq.fin
  obtain ⟨δ,hδ,hδ'⟩ := exists_rat_btwn he
  let g : Path := λ z ↦ if p z = 0 then (δ : ℝ) else 0
  have hg : Step g := by
    refine hp.apply₂ hp (λ a _ ↦ if a = 0 then (δ:ℝ) else 0) ?_
    intro a _
    split
    · exact ⟨_,rfl⟩
    · exact ⟨0,by simp⟩
  let m := max 0 (1-p t)
  have hm : Step (λ _ ↦ m) := by
    obtain ⟨v,hv⟩ := hp.rat t
    exact Step.const ⟨max 0 (1-v),by simp [m,hv]⟩
  let r : Path := λ z ↦ if z < t then 0 else if z < u then m else g z
  refine ⟨r,Step.zero.splice (hm.splice hg u) t,?_,?_,u,?_,?_⟩
  · intro z
    change (0:ℝ) ≤ r z
    unfold r g m
    split_ifs <;> first | exact lr | exact hδ.le | exact le_max_left _ _
  · intro z
    change r z ≤ q z
    dsimp only [r]
    split
    · exact hq0 z
    next hz =>
      split
      next hzu =>
        rw [h₁ z (not_lt.1 hz) (minL.1 hzu).2]
        exact max_le (hq0 t) (by linarith)
      next _ =>
        unfold g
        split
        next hpz =>
          have hzz := hpos z (hbt.trans_le (not_lt.1 hz))
          rw [hpz,zA] at hzz
          exact hδ'.le.trans (he' z hzz)
        next _ => exact hq0 z
  · intro a ha
    obtain ⟨z,hz,hzu⟩ := eB (mxL ha htu)
    obtain ⟨haz,htz⟩ := maxL.1 hz
    refine ⟨z,haz,hzu,?_⟩
    simp only [aAt,r,ifN (not_lt.2 htz.le),iP hzu,
      h₀ z htz.le (minL.1 hzu).1]
    linarith [show 1-p t ≤ m from le_max_right _ _]
  · intro z hz
    have htz := htu.trans_le hz
    simp only [aAt,r,ifN (not_lt.2 htz.le),ifN (not_lt.2 hz),g]
    split
    next h => simpa [h] using hδ
    next h => exact (a0 (p z)).symm ▸ lt_of_le_of_ne (hp0 z) (Ne.symm h)
end

section

/-! ## Oscillations give an idempotent ideal -/

structure Blocks (q : Path) (x : ℚ) where
  a : ℕ → ℚ
  b : ℕ → ℚ
  ab : ∀ n, a n < b n
  bx : ∀ n, b n < x
  sep : ∀ n, b n < a (n+1)
  high : ∀ n t, a n ≤ t → t ≤ b n → 1 ≤ q t
  cofinal : ∀ y < x, ∃ n, y < a n

lemma make_blocks {q : Path} {x : ℚ} (hq : Wide q) (hx : Peak q x) :
    Nonempty (Blocks q x) := by
  have step : ∀ (n : ℕ) (y : Set.Iio x), ∃ (s : ℚ) (z : Set.Iio x),
      y.1 < s ∧ s < z.1 ∧ x - 1 / ((n:ℚ)+1) < s ∧
        ∀ t, s ≤ t → t ≤ z.1 → 1 ≤ q t := λ n y ↦ by
    have hh : x - 1 / ((n:ℚ)+1) < x := sub_lt_self _ (by positivity)
    obtain ⟨s,hs,hsx,hqs⟩ := hx.1 _ (mxL y.2 hh)
    obtain ⟨c,hc,hqc⟩ := hq.right s
    obtain ⟨z,hz,hz'⟩ := eB (lt_min hsx hc)
    obtain ⟨hzx,hzc⟩ := minL.1 hz'
    exact ⟨s,⟨z,hzx⟩,(maxL.1 hs).1,hz,(maxL.1 hs).2,
      λ t ht ht' ↦ by rw [hqc t ht (lt_of_le_of_lt ht' hzc)]; exact hqs⟩
  choose s z h using step
  let y : ℕ → Set.Iio x := Nat.rec ⟨x-1,by change x-1 < x; linarith⟩ (λ n t ↦ z n t)
  refine ⟨⟨λ n ↦ s n (y n),λ n ↦ (y (n+1)).1,λ n ↦ (h n (y n)).2.1,
    λ n ↦ (y (n+1)).2,λ n ↦ (h (n+1) (y (n+1))).1,λ n ↦ (h n (y n)).2.2.2,?_⟩⟩
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
  exact ⟨n,lt_trans (by linarith : t < x - 1 / ((n:ℚ)+1)) (h n (y n)).2.2.1⟩

variable {q : Path} {x : ℚ}

variable (u : Blocks q x)

def Blocks.sg (t : ℚ) : ℚ :=
  if ∃ i, u.a i ≤ t ∧ t < u.b i then 1 else 0

lemma Blocks.ordered {i j : ℕ} (h : i < j) : u.b i < u.a j := by
  have ha : StrictMono u.a := strictMono_nat_of_lt_succ λ n ↦ (u.ab n).trans (u.sep n)
  exact (u.sep i).trans_le (ha.monotone h)

lemma Blocks.on (i : ℕ) : u.sg (u.a i) = 1 :=
  iP ⟨i,lr,u.ab i⟩

lemma Blocks.off (i : ℕ) : u.sg (u.b i) = 0 := by
  apply ifN
  rintro ⟨j,hl,hr⟩
  rcases lt_trichotomy i j with h|h|h
  · exact (u.ordered h).not_ge hl
  · exact hr.ne (cg u.b h)
  · exact hr.not_ge ((u.ordered h).trans (u.ab i)).le

lemma Blocks.after {t : ℚ} (h : x ≤ t) : u.sg t = 0 := by
  apply ifN
  rintro ⟨i,_,hi⟩
  exact hi.not_ge ((u.bx i).le.trans h)

lemma Blocks.left_near {t : ℚ} (ht : t < x) :
    ∃ s, s < t ∧ ∃ c, ∀ y, s < y → y < t → u.sg y = c := by
  have h : ∃ n, t ≤ u.b n := by
    obtain ⟨n,hn⟩ := u.cofinal t ht
    exact ⟨n,(hn.trans (u.ab n)).le⟩
  let n := Nat.find h
  have ht' : t ≤ u.b n := Nat.find_spec h
  rcases ltG (u.a n) t with ha|ha
  · exact ⟨_,ha,1,λ y h₁ h₂ ↦ iP ⟨n,h₁.le,h₂.trans_le ht'⟩⟩
  have lower : ∃ s, s < t ∧ ∀ i < n, u.b i ≤ s := by
    by_cases hn : n = 0
    · exact ⟨t-1, by linarith, λ i hi ↦ by omega⟩
    refine ⟨u.b (n-1), not_le.1 (Nat.find_min h (show n-1 < n by omega)), ?_⟩
    intro i hi
    rcases (show i ≤ n-1 by omega).eq_or_lt with he|he
    · rw [he]
    · exact ((u.ordered he).trans (u.ab _)).le
  obtain ⟨s,hs,hs'⟩ := lower
  refine ⟨s,hs,0,λ y h₁ h₂ ↦ ?_⟩
  apply ifN
  rintro ⟨i,hi,hi'⟩
  rcases lt_trichotomy i n with l|e|r
  · exact h₁.not_ge (hi'.le.trans (hs' i l))
  · exact h₂.not_ge (ha.trans ((cg u.a e.symm).le.trans hi))
  · exact h₂.not_ge (ht'.trans ((u.ordered r).le.trans hi))

lemma Blocks.right : RightG u.sg := λ t ↦ by
  by_cases ht : t < x
  · have h : ∃ n, t < u.b n := by
      obtain ⟨n,hn⟩ := u.cofinal t ht
      exact ⟨n,hn.trans (u.ab n)⟩
    let n := Nat.find h
    have ht' : t < u.b n := Nat.find_spec h
    rcases ltG t (u.a n) with ha|ha
    · have gap : ∀ y, t ≤ y → y < u.a n → u.sg y = 0 := λ y h₁ h₂ ↦ by
        apply ifN
        rintro ⟨i,hi,hi'⟩
        rcases lt_trichotomy i n with l|e|r
        · exact Nat.find_min h l (h₁.trans_lt hi')
        · exact h₂.not_ge ((cg u.a e.symm).le.trans hi)
        · exact h₂.not_ge (((u.ab n).trans (u.ordered r)).le.trans hi)
      exact ⟨_,ha,λ y h₁ h₂ ↦ (gap y h₁ h₂).trans (gap t lr ha).symm⟩
    · exact ⟨_,ht',λ y h₁ h₂ ↦ by
        unfold sg
        rw [iP ⟨n,ha.trans h₁,h₂⟩,iP ⟨n,ha,ht'⟩]⟩
  · exact ⟨t+1,by linarith,λ y hy _ ↦
      (u.after ((not_lt.1 ht).trans hy)).trans (u.after (not_lt.1 ht)).symm⟩

lemma Blocks.tag_before {s : ℚ} (hs : s < x) :
    mark u.sg s = (u.sg s : ℝ) := by
  have hl : LeftG (cut u.sg s) := λ t ↦ by
    rcases le_or_gt t s with ht|ht
    · obtain ⟨b,hb,c,hc⟩ := u.left_near (ht.trans_lt hs)
      exact ⟨_,hb,c,λ y h₁ h₂ ↦ by rw [cut,iP (h₂.trans_le ht),hc y h₁ h₂]⟩
    · exact ⟨s,ht,0,λ y h₁ _ ↦ by rw [cut,ifN h₁.not_gt]⟩
  rw [mark,tag_zero hl,a0]

lemma Blocks.tag_after {s : ℚ} (hs : x ≤ s) :
    mark u.sg s = tag u.sg := by
  have he : cut u.sg s = u.sg := by
    ext t
    by_cases ht : t < s
    · rw [cut,iP ht]
    · rw [cut,ifN ht,u.after (hs.trans (not_lt.1 ht))]
  rw [mark, he, u.after hs,Rat.cast_zero,zA]

lemma Blocks.wide : Wide (mark u.sg) := by
  refine ⟨?_,?_,u.sg,rfl⟩
  · intro t
    rcases ltG t x with h|h
    · obtain ⟨c,hc,hc'⟩ := u.right t
      exact ⟨min c x,lt_min hc h,λ y h₁ h₂ ↦ by
        rw [u.tag_before (minL.1 h₂).2,u.tag_before h,hc' y h₁ (minL.1 h₂).1]⟩
    · exact ⟨t+1,by linarith,λ y hy _ ↦ (u.tag_after (h.trans hy)).trans (u.tag_after h).symm⟩
  · refine (Set.finite_singleton (tag u.sg) |>.insert 0 |>.insert 1).subset ?_
    rintro _ ⟨t,rfl⟩
    by_cases ht : t < x
    · rw [u.tag_before ht,sg]
      split <;> simp
    · simp [u.tag_after (not_lt.1 ht)]

lemma split_peak (hq : Wide q) (hn : 0 ≤ q) (hb : Bad q) :
    ∃ g, Wide g ∧ 0 ≤ g ∧ g ≤ q ∧ Bad g ∧ Bad (q-g) := by
  obtain ⟨x,hx⟩ := hb
  obtain ⟨u⟩ := make_blocks hq hx
  obtain ⟨e,he,he'⟩ := tiny hq.fin
  obtain ⟨d,hd,hd'⟩ := exists_rat_btwn
    (show -tag u.sg < e-tag u.sg by linarith)
  let p : Path := λ t ↦ if t < x then 0 else (d : ℝ)
  have hp : Step p := Step.zero.splice (Step.const (c:=(d:ℝ)) ⟨d,rfl⟩) x
  let g := mark u.sg + p
  have hbefore : ∀ t, t < x → g t = (u.sg t : ℝ) := λ t ht ↦ by
    simp [g,p,ht,u.tag_before ht]
  have hafter : ∀ t, x ≤ t → 0 < g t ∧ g t < q t := λ t ht ↦ by
    have htq := he' t (hx.2 t ht)
    simp only [g,p,aAt,ifN (not_lt.2 ht),u.tag_after ht]
    constructor <;> linarith
  have hbounds : ∀ t, 0 ≤ g t ∧ g t ≤ q t := λ t ↦ by
    rcases ltG t x with h|h
    · rw [hbefore t h, Blocks.sg]
      split
      next h =>
        obtain ⟨n,hn₁,hn₂⟩ := h
        rw [Rat.cast_one]
        exact ⟨zero_le_one,u.high n t hn₁ hn₂.le⟩
      next _ =>
        rw [Rat.cast_zero]
        exact ⟨lr,hn t⟩
    · exact ⟨(hafter t h).1.le,(hafter t h).2.le⟩
  refine ⟨g,u.wide.add hp.wide,λ t ↦ (hbounds t).1,λ t ↦ (hbounds t).2,
    ⟨x,?_,λ t ht ↦ (hafter t ht).1⟩,x,?_,λ t ht ↦ sub_pos.2 (hafter t ht).2⟩
  · intro b hb
    obtain ⟨n,hn⟩ := u.cofinal b hb
    have hax := (u.ab n).trans (u.bx n)
    exact ⟨_,hn,hax, by rw [hbefore _ hax,u.on,Rat.cast_one]⟩
  · intro b hb
    obtain ⟨n,hn⟩ := u.cofinal b hb
    refine ⟨_,hn.trans (u.ab n),u.bx n,?_⟩
    rw [Pi.sub_apply,hbefore _ (u.bx n),u.off,Rat.cast_zero,sub_zero]
    exact u.high n _ (u.ab n).le lr
end

section

/-! ## Passing from functions to the exponents of monomials -/

def small : AddSubmonoid Path where
  carrier := {p | Step p ∧ 0 ≤ p}
  zero_mem' := ⟨Step.zero,lr⟩
  add_mem' := λ {_ _} a b ↦ ⟨a.1.add b.1,add_nonneg a.2 b.2⟩

def large : AddSubmonoid Path where
  carrier := {q | Wide q ∧ 0 ≤ q}
  zero_mem' := ⟨Step.zero.wide,lr⟩
  add_mem' := λ {_ _} a b ↦ ⟨a.1.add b.1,add_nonneg a.2 b.2⟩

abbrev P := ↥small
abbrev Q := ↥large

def inc : P →+ Q where
  toFun p := ⟨p.val,p.property.1.wide,p.property.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma inc_inj : inj inc :=
  λ _ _ h ↦ sE (cg (λ z : Q ↦ z.val) h)

def I (p : P) : Prop := Bad p.val
def J (q : Q) : Prop := Bad q.val

lemma I_up {p : P} (h : I p) (r : P) : I (p+r) :=
  Bad.mono h (le_add_of_nonneg_right r.property.2)
lemma J_up {q : Q} (h : J q) (r : Q) : J (q+r) :=
  Bad.mono h (le_add_of_nonneg_right r.property.2)

lemma notJ0 : ¬J 0 := by
  rintro ⟨x,hx⟩
  exact lt_irrefl (0:ℝ) (hx.2 x lr)

def distP : P := ⟨1,Step.one, λ _ ↦ zero_le_one⟩

lemma distinguished_mem : I distP := one_bad

lemma distinguished_unsplit {p r : P} (hp : I p) (hr : I r) :
    p + r ≠ distP :=
  λ h ↦ cannot_split_one p.property.1 r.property.1 hp hr (cg Subtype.val h)

lemma J_split {q : Q} (h : J q) : ∃ y z : Q, J y ∧ J z ∧ y+z = q := by
  obtain ⟨w,hw,h0,hq,hy,hz⟩ := split_peak q.property.1 q.property.2 h
  exact ⟨⟨w,hw,h0⟩,⟨q.val-w,q.property.1.sub hw,sub_nonneg.2 hq⟩,
    hy,hz,sE (add_sub_cancel _ _)⟩

lemma trim_exp {p : P} {q : Q} (hn : ¬J q) (h : J (inc p + q)) :
    ∃ r : P, ∃ y : Q, inc r + y = q ∧ I (p+r) := by
  obtain ⟨w,hw,h0,hq,hi⟩ :=
    trim p.property.1 p.property.2 q.property.1 q.property.2 hn h
  exact ⟨⟨w,hw,h0⟩,⟨q.val-w,q.property.1.sub hw.wide,sub_nonneg.2 hq⟩,
    sE (add_sub_cancel _ _),hi⟩

lemma half_P (p : P) : ∃ r : P, r+r = p := by
  have h : Step (λ t ↦ p.val t / 2) :=
    p.property.1.apply₂ p.property.1 (λ x _ ↦ x / 2) (λ a _ ↦ ⟨a/2,by simp⟩)
  refine ⟨⟨_,h, λ t ↦ div_nonneg (p.property.2 t) (by norm_num : (0:ℝ) ≤ 2)⟩,sE ?_⟩
  exact funext λ t ↦ add_halves _

lemma half_Q (q : Q) : ∃ r : Q, r+r = q := by
  have h : Wide (λ t ↦ q.val t / 2) := by
    simpa [div_eq_mul_inv,mc] using q.property.1.smul (1/2)
  refine ⟨⟨_,h, λ t ↦ div_nonneg (q.property.2 t) (by norm_num : (0:ℝ) ≤ 2)⟩,sE ?_⟩
  exact funext λ t ↦ add_halves _

lemma double_inj {T : AddSubmonoid Path} : inj (λ x : T ↦ x+x) := λ a b h ↦ by
  apply sE
  ext t
  have he : a.val t + a.val t = b.val t + b.val t :=
    cg (λ z : T ↦ z.val t) h
  linarith

def Same (q r : Q) : Prop := Step (q.val - r.val)

lemma same_shift (q : Q) (p : P) : Same (inc p + q) q := by
  change Step ((p.val + q.val) - q.val)
  rw [add_sub_cancel_right]
  exact p.property.1

lemma Same.symm {q r : Q} (h : Same q r) : Same r q := by
  have hh := Step.zero.sub h
  unfold Same
  simpa only [zero_sub,neg_sub] using hh

lemma Same.trans {a b c : Q} (h : Same a b) (h' : Same b c) : Same a c := by
  have hh := Step.add h h'
  rw [sub_add_sub_cancel] at hh
  exact hh

lemma same_self (q : Q) : Same q q := by
  unfold Same
  rw [sub_self]
  exact Step.zero

lemma same_zero {q : Q} (h : Same q 0) : ∃ p, inc p = q := by
  change Step (q.val - 0) at h
  rw [sub_zero] at h
  exact ⟨⟨q.val,h,q.property.2⟩,rfl⟩

lemma lower_pair {q r : Q} (h : Same q r) :
    ∃ y : Q, ∃ a b : P, inc a + y = q ∧ inc b + y = r := by
  let y : Path := q.val ⊓ r.val
  let a : Path := (q.val-r.val) ⊔ 0
  let b : Path := (r.val-q.val) ⊔ 0
  have ha : Step a := Step.supremum h Step.zero
  have hb : Step b := Step.supremum h.symm Step.zero
  have e : a + y = q.val := by
    ext t
    change max (q.val t-r.val t) 0 + min (q.val t) (r.val t) = q.val t
    rcases le_total (q.val t) (r.val t) with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.2 h),zA]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.2 h),sub_add_cancel]
  have hy : Wide y := by
    have he : q.val - a = y := by rw [← e,add_sub_cancel_left]
    exact he ▸ q.property.1.sub ha.wide
  refine ⟨⟨y,hy,le_inf q.property.2 r.property.2⟩,⟨a,ha,le_sup_right⟩,
    ⟨b,hb,le_sup_right⟩, sE e,sE ?_⟩
  change b + y = r.val
  ext t
  change max (r.val t-q.val t) 0 + min (q.val t) (r.val t) = r.val t
  rcases le_total (q.val t) (r.val t) with ht|ht
  · rw [min_eq_left ht,max_eq_left (sub_nonneg.2 ht),sub_add_cancel]
  · rw [min_eq_right ht,max_eq_right (sub_nonpos.2 ht),zA]
end

section
open AddMonoidAlgebra
variable (K : Type u) [Field K]

section

/-! ## Monomial ideals, supports and quotient rings -/

class Binary : Prop where
  cases' : ∀ c : K, c = 0 ∨ c = 1

variable {M : Type} [AddCommMonoid M]

def X (a : M) : AM K M := single a 1

lemma X_zero : X K (0 : M) = 1 := rfl

lemma X_add (a b : M) : X K (a+b) = X K a * X K b := by
  simp [X,single_mul_single]

def monId (D : M → Prop) : Ideal (AM K M) :=
  Ideal.span {z | ∃ m, D m ∧ z = X K m}

lemma monId_le {D : M → Prop} {U : Ideal (AM K M)} :
    monId K D ≤ U ↔ ∀ m, D m → X K m ∈ U := by
  rw [monId,Ideal.span_le]
  exact ⟨λ h m hm ↦ h ⟨m,hm,rfl⟩,λ h _ ⟨m,hm,he⟩ ↦ he.symm ▸ h m hm⟩

lemma X_mem {D : M → Prop} {m : M} (h : D m) : X K m ∈ monId K D :=
  Ideal.subset_span ⟨m,h,rfl⟩

lemma coeff_out {D : M → Prop} (hu : ∀ {m}, D m → ∀ n, D (m+n))
    {z : AM K M} (hz : z ∈ monId K D)
    {t : M} (ht : ¬D t) : z.coeff t = 0 := by
  have aux : ∀ w : AM K M, (z*w).coeff t = 0 := by
    change z ∈ Submodule.span (AM K M) {z | ∃ m, D m ∧ z = X K m} at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨m,hm,rfl⟩ := hz
      intro w
      induction w using indA with
      | zero => simp
      | add a b ha hb => simp only [mul_add, coeff_add, Finsupp.add_apply,ha,hb,a0]
      | single n r =>
        have hne : m+n ≠ t := λ e ↦ ht (e ▸ hu hm n)
        simp [X,single_mul_single, hne]
    | zero => simp
    | add a b _ _ ha hb =>
      intro w
      simp only [add_mul,coeff_add,Finsupp.add_apply,ha,hb,a0]
    | smul a x _ h =>
      intro w
      rw [smul_eq_mul,mc a,mul_assoc]
      exact h _
  simpa using aux 1

lemma X_out {D : M → Prop} (hu : ∀ {m}, D m → ∀ n, D (m+n))
    {t : M} (h : ¬D t) : X K t ∉ monId K D := λ h' ↦ by
  have hh := coeff_out K hu h' h
  simp [X] at hh

lemma unsplit : X K distP ∉ monId K I ^ 2 := by
  let E (c : P) := ∃ a b, I a ∧ I b ∧ a+b = c
  have hu : ∀ {m}, E m → ∀ n, E (m+n) := by
    rintro _ ⟨a,b,ha,hb,rfl⟩ n
    exact ⟨a,b+n,ha,I_up hb n,(aa _ _ _).symm⟩
  have he : ¬E distP := by
    rintro ⟨a,b,ha,hb,he⟩
    exact distinguished_unsplit ha hb he
  suffices monId K I ^ 2 ≤ monId K E from λ h ↦ X_out K hu he (this h)
  rw [sq,monId,Ideal.span_mul_span,Ideal.span_le]
  intro z hz
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩ := Set.mem_mul.1 hz
  rw [← X_add]
  exact X_mem K (D:=E) ⟨a,b,ha,hb,rfl⟩

lemma idempotent_J : monId K J ≤ monId K J ^ 2 := by
  rw [monId_le K,sq]
  intro m hm
  obtain ⟨a,b,ha,hb,rfl⟩ := J_split hm
  rw [X_add]
  exact Ideal.mul_mem_mul (X_mem K ha) (X_mem K hb)

lemma binary_induction [Binary K] {C : AM K M → Prop}
    (z : AM K M) (zero : C 0) (add : ∀ a b, C a → C b → C (a+b))
    (single : ∀ m, C (X K m)) : C z := by
  induction z using indA with
  | zero => exact zero
  | add a b ha hb => exact add a b ha hb
  | single m c =>
    rcases Binary.cases' c with rfl|rfl
    · simpa using zero
    · exact single m

abbrev A := AM K P ⧸ monId K I
abbrev B := AM K Q ⧸ monId K J
abbrev T := AM K P ⧸ monId K I ^ 2

def mkA := qmk (monId K I)
def mkB := qmk (monId K J)
def mkT := qmk (monId K I ^ 2)
def bM (p : P) : A K := mkA K (X K p)
def topMon (q : Q) : B K := mkB K (X K q)
def incl := mapDomainRingHom K inc

lemma incl_X (p : P) : incl K (X K p) = X K (inc p) :=
  domS

def into : A K →+* B K :=
  Ideal.Quotient.lift _ ((mkB K).comp (incl K)) (by
    suffices monId K I ≤ kr ((mkB K).comp (incl K)) from λ _ h ↦ this h
    rw [monId_le]
    intro p hp
    rw [RingHom.mem_ker, rC, incl_X]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (X_mem K (D:=J) hp))

instance algAB : Algebra (A K) (B K) := (into K).toAlgebra

lemma into_mk (z : AM K P) :
    am (A K) (B K) (mkA K z) = mkB K (incl K z) := rfl

lemma into_base (p : P) :
    am (A K) (B K) (bM K p) = topMon K (inc p) := by
  rw [bM,into_mk,incl_X]
  rfl

lemma base_zero : bM K 0 = 1 := by
  rw [bM,X_zero,m1]

lemma top_zero : topMon K 0 = 1 := by
  rw [topMon,X_zero,m1]

lemma base_add (p r : P) :
    bM K (p+r) = bM K p * bM K r := by
  simp only [bM,X_add,map_mul]

lemma top_add (q r : Q) :
    topMon K (q+r) = topMon K q * topMon K r := by
  simp only [topMon,X_add,map_mul]

lemma base_bad {p : P} (hp : I p) : bM K p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (X_mem K hp)

lemma top_bad {q : Q} (hq : J q) : topMon K q = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (X_mem K hq)

lemma mon_smul (p : P) (q : Q) :
    bM K p • topMon K q = topMon K (inc p + q) := by
  rw [smD,into_base,top_add]

lemma A_ind [Binary K] {C : A K → Prop} (z : A K)
    (zero : C 0) (add : ∀ a b, C a → C b → C (a+b)) (single : ∀ p, C (bM K p)) :
    C z := by
  obtain ⟨u,rfl⟩ := qO z
  refine binary_induction K (C:=λ u ↦ C (mkA K u)) u ?_ ?_ single
  · rw [m0]; exact zero
  · intro a b ha hb
    rw [mA]
    exact add _ _ ha hb

lemma B_ind [Binary K] {C : B K → Prop} (z : B K)
    (zero : C 0) (add : ∀ a b, C a → C b → C (a+b)) (single : ∀ q, C (topMon K q)) :
    C z := by
  obtain ⟨u,rfl⟩ := qO z
  refine binary_induction K (C:=λ u ↦ C (mkB K u)) u ?_ ?_ single
  · rw [m0]; exact zero
  · intro a b ha hb
    rw [mA]
    exact add _ _ ha hb
end

section

/-! ## Lifts across arbitrary square-zero surjections -/

lemma proj_le : monId K I ^ 2 ≤ monId K I := by
  rw [sq]
  exact Ideal.mul_le_right

def project : T K →+* A K := Ideal.Quotient.factor (proj_le K)

lemma project_surj : onto (project K) :=
  Ideal.Quotient.factor_surjective _

lemma project_ker : (kr (project K)) ^ 2 = ⊥ := by
  rw [project,Ideal.Quotient.factor_ker,← Ideal.map_pow,mKer,
    Ideal.mk_ker]

lemma project_mk (z : AM K P) :
    project K (mkT K z) = mkA K z := rfl

variable [Binary K]

lemma char_two : (1:K) + 1 = 0 := by
  rcases Binary.cases' ((1:K)+1) with h|h
  · exact h
  · exact (one_ne_zero (add_left_cancel (h.trans (a0 (1:K)).symm))).elim

lemma from_two {R : Type*} [CR R] (f : K →+* R) : (1:R)+1 = 0 := by
  simpa using cg f (char_two K)

lemma unique_from_K {R : Type*} [CR R] (f g : K →+* R) : f = g := by
  ext z
  rcases Binary.cases' z with rfl|rfl <;> simp

variable {R S : Type*} [CR R] [CR S]

lemma sq_add (h : (1:R)+1 = 0) (x y : R) :
    (x+y)^2 = x^2 + y^2 := by
  have h2 : (2:R) = 0 := by rw [one_add_one_eq_two] at h; exact h
  rw [add_sq,h2,zm,zm,a0]

lemma same_sq {π : R →+* S} (h : (1:R)+1 = 0) (hk : (kr π)^2 = ⊥)
    {x y : R} (e : π x = π y) : x^2 = y^2 := by
  have hx : x-y ∈ kr π := by rw [RingHom.mem_ker,map_sub,e,sub_self]
  have he : (x-y)^2 ∈ (kr π)^2 := Ideal.pow_mem_pow hx _
  rw [hk, Ideal.mem_bot] at he
  have ht := sq_add h (x-y) y
  rwa [sub_add_cancel,he,zA] at ht

def squareLift (π : R →+* S) (hπ : onto π)
    (hk : (kr π)^2 = ⊥) (h : (1:R)+1 = 0) : S →+* R where
  toFun s := (hπ s).choose ^ 2
  map_one' :=
    (same_sq h hk ((hπ 1).choose_spec.trans (m1 π).symm)).trans (one_pow 2)
  map_zero' :=
    (same_sq h hk ((hπ 0).choose_spec.trans (m0 π).symm)).trans (zero_pow (by decide))
  map_add' := λ a b ↦ by
    rw [← sq_add h]
    exact same_sq h hk (by rw [mA,(hπ _).choose_spec,(hπ a).choose_spec,(hπ b).choose_spec])
  map_mul' := λ a b ↦ by
    rw [← mul_pow]
    exact same_sq h hk (by rw [map_mul,(hπ _).choose_spec,(hπ a).choose_spec,(hπ b).choose_spec])

lemma squareLift_proj (π : R →+* S) (hπ : onto π)
    (hk : (kr π)^2 = ⊥) (h : (1:R)+1 = 0) (s : S) :
    π (squareLift π hπ hk h s) = s^2 := by
  change π ((hπ s).choose ^ 2) = _
  rw [mP,(hπ s).choose_spec]

def halfQ : Q →+ Q where
  toFun q := (half_Q q).choose
  map_zero' := by
    apply double_inj
    exact (half_Q 0).choose_spec.trans (zA _).symm
  map_add' := λ x y ↦ by
    apply double_inj
    dsimp only
    rw [(half_Q _).choose_spec,add_add_add_comm,(half_Q x).choose_spec,(half_Q y).choose_spec]

def liftAux (π : R →+* S) (hπ : onto π) (hk : (kr π)^2 = ⊥)
    (h : (1:R)+1 = 0) (f : B K →+* S) : AM K Q →+* R :=
  (squareLift π hπ hk h).comp (f.comp ((mkB K).comp (mapDomainRingHom K halfQ)))

lemma liftAux_ok (π : R →+* S) (hπ : onto π) (hk : (kr π)^2 = ⊥)
    (h : (1:R)+1 = 0) (f : B K →+* S) (z : AM K Q) :
    π (liftAux K π hπ hk h f z) = f (mkB K z) := by
  refine binary_induction K (C:=λ w ↦ π (liftAux K π hπ hk h f w) = f (mkB K w)) z ?_ ?_ ?_
  · simp
  · intro a b ha hb
    rw [mA,mA,ha,hb,mA,mA]
  · intro q
    have he : mapDomainRingHom K halfQ (X K q) = X K (halfQ q) :=
      domS
    have hh : halfQ q + halfQ q = q := (half_Q q).choose_spec
    rw [liftAux, rC, rC, rC,he,
      squareLift_proj,← mP,← mP,sq,← X_add,hh]

lemma lift_B (π : R →+* S) (hπ : onto π) (hk : (kr π)^2 = ⊥)
    (h : (1:R)+1 = 0) (f : B K →+* S) :
    ∃ g : B K →+* R, π.comp g = f := by
  let l := liftAux K π hπ hk h f
  have hmap : Ideal.map l (monId K J) ≤ kr π := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    change π (liftAux K π hπ hk h f z) = 0
    rw [liftAux_ok,show mkB K z = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hz,m0]
  have kill : monId K J ≤ kr l := by
    rw [← mKer]
    apply le_bot_iff.mp
    calc
      Ideal.map l (monId K J) ≤ Ideal.map l ((monId K J)^2) :=
        Ideal.map_mono (idempotent_J K)
      _ = (Ideal.map l (monId K J))^2 := Ideal.map_pow _ _ _
      _ ≤ (kr π)^2 := Ideal.pow_right_mono hmap _
      _ = ⊥ := hk
  refine ⟨Ideal.Quotient.lift _ l (λ _ hz ↦ kill hz),?_⟩
  apply RingHom.ext
  intro z
  obtain ⟨w,rfl⟩ := qO z
  exact liftAux_ok K π hπ hk h f w

lemma uniq_A {π : R →+* S} (hk : (kr π)^2 = ⊥)
    (h : (1:R)+1 = 0) (g f : A K →+* R) (he : π.comp g = π.comp f) : g = f := by
  apply RingHom.ext
  intro z
  refine A_ind K (C:=λ t ↦ g t = f t) z ?_ ?_ ?_
  · simp
  · intro a b ha hb
    rw [mA,ha,hb,mA]
  · intro p
    obtain ⟨r,hr⟩ := half_P p
    rw [← hr, base_add, ← sq, mP, mP]
    exact same_sq h hk (DFunLike.congr_fun he (bM K r))

def constA := (mkA K).comp (am K (AM K P))
def constT := (mkT K).comp (am K (AM K P))
def constB := (into K).comp (constA K)

lemma no_section (g : A K →+* T K) (h : (project K).comp g = RingHom.id _) : False := by
  have hu : ∀ p, g (bM K p) = mkT K (X K p) := λ p ↦ by
    obtain ⟨r,hr⟩ := half_P p
    rw [← hr,base_add,X_add,← sq,← sq,mP,mP]
    apply same_sq (from_two K (constT K)) (project_ker K)
    exact DFunLike.congr_fun h (bM K r)
  have he := hu distP
  rw [base_bad K distinguished_mem,m0] at he
  exact unsplit K (Ideal.Quotient.eq_zero_iff_mem.1 he.symm)
end

section
open scoped TensorProduct

section

/-! ## Testing equality in the two quotients -/

variable {M : Type} [AddCommMonoid M]

lemma support_in [Binary K] {z : AM K M} {D : M → Prop}
    (hz : ∀ m ∈ z.coeff.support, D m) : z ∈ monId K D := by
  rw [← sum_coeff_single z]
  unfold Finsupp.sum
  apply Ideal.sum_mem
  intro m hm
  rcases Binary.cases' (z.coeff m) with he|he
  · exact (Finsupp.mem_support_iff.1 hm he).elim
  · rw [he]
    exact X_mem K (hz m hm)

variable {D : M → Prop} (hu : ∀ {m}, D m → ∀ n, D (m+n)) (t : M) (ht : ¬D t)

def evalAt : (AM K M ⧸ monId K D) →+ K :=
  QuotientAddGroup.lift (monId K D).toAddSubgroup
    { toFun := λ z ↦ z.coeff t
      map_zero' := rfl
      map_add' := λ _ _ ↦ rfl } (λ _ hz ↦ coeff_out K hu hz ht)

lemma evalAt_mk (z : AM K M) :
    evalAt K hu t ht (qmk _ z) = z.coeff t := rfl

lemma eval_X (m : M) :
    evalAt K hu t ht (qmk _ (X K m)) = if m = t then 1 else 0 := by
  rw [evalAt_mk,X,coeff_single,Finsupp.single_apply]

lemma detect [Binary K] {D : M → Prop} (hu : ∀ {m}, D m → ∀ n, D (m+n))
    (z : AM K M ⧸ monId K D)
    (h : ∀ t, ∀ ht : ¬ D t, evalAt K hu t ht z = 0) : z = 0 := by
  obtain ⟨w,rfl⟩ := qO z
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply support_in
  intro m hm
  by_contra hn
  exact Finsupp.mem_support_iff.1 hm (h m hn)

lemma inc_bad {p : P} (hp : I p) : J (inc p) := hp

lemma acts_add (a b : A K) (x : B K) : (a+b) • x = a • x + b • x := by
  simp only [smD, mA, add_mul]

lemma acts_zero (x : B K) : (0:A K) • x = 0 := by
  rw [smD,m0,zm]

variable [Binary K]

lemma eval_shift (a : A K) (q : Q) (p : P) (h : ¬J (inc p + q)) :
    evalAt K J_up (inc p + q) h (a • topMon K q) =
      evalAt K I_up p (λ hp ↦ h (J_up (inc_bad hp) q)) a := by
  refine A_ind K (C:=λ z ↦ evalAt K J_up (inc p + q) h (z • topMon K q) =
      evalAt K I_up p (λ hp ↦ h (J_up (inc_bad hp) q)) z) a ?_ ?_ ?_
  · rw [acts_zero,m0,m0]
  · intro b c hb hc
    rw [acts_add,mA,hb,hc,mA]
  · intro b
    rw [mon_smul]
    unfold topMon bM mkA mkB
    rw [eval_X,eval_X,add_left_inj, inc_inj.eq_iff]

lemma inject_into : inj (am (A K) (B K)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  refine detect K I_up a (λ t ht ↦ ?_)
  have hj : ¬ J (inc t + 0) := by rw [a0]; exact ht
  have he := eval_shift K a 0 t hj
  rw [top_zero,smD,ha,zm,m0] at he
  exact he.symm

lemma eval_else (a : A K) (q t : Q) (ht : ¬J t) (h : ¬Same t q) :
    evalAt K J_up t ht (a • topMon K q) = 0 := by
  refine A_ind K (C:=λ z ↦ evalAt K J_up t ht (z • topMon K q) = 0) a ?_ ?_ ?_
  · rw [acts_zero,m0]
  · intro b c hb hc
    rw [acts_add,mA,hb,hc,zA]
  · intro p
    have hn : inc p + q ≠ t := λ e ↦ h (e ▸ same_shift q p)
    rw [mon_smul,topMon,mkB,eval_X,ifN hn]

lemma cancelled_terms (z : AM K P) (q : Q)
    (h : mkA K z • topMon K q = 0) :
    ∀ p ∈ z.coeff.support, J (inc p + q) := λ p hp ↦ by
  by_contra hn
  have he := eval_shift K (mkA K z) q p hn
  rw [h,m0] at he
  exact Finsupp.mem_support_iff.1 hp he.symm

lemma simultaneous_trim (s : Finset P) (q : Q) (hn : ¬J q)
    (hs : ∀ p ∈ s, J (inc p + q)) :
    ∃ r : P, ∃ y : Q, inc r + y = q ∧ ∀ p ∈ s, I (p+r) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,q,by rw [m0,zA],by simp⟩
  | @insert p s _ ih =>
    obtain ⟨r,y,hr,hI⟩ := ih (λ b hb ↦ hs b (Finset.mem_insert_of_mem hb))
    have hn' : ¬ J y := λ hy ↦ hn (by rw [← hr,add_comm]; exact J_up hy _)
    have hj : J (inc (p+r)+y) := by
      rw [mA,aa,hr]
      exact hs p (Finset.mem_insert_self _ _)
    obtain ⟨b,z,hb,hi⟩ := trim_exp hn' hj
    refine ⟨r+b,z,by rw [mA,aa,hb,hr],λ a ha ↦ ?_⟩
    rw [← aa]
    rcases Finset.mem_insert.1 ha with rfl|ha
    · exact hi
    · exact I_up (hI a ha) b

lemma clear_kernel (a : A K) (q : Q) (hn : ¬J q)
    (h : a • topMon K q = 0) :
    ∃ r : P, ∃ y : Q, inc r + y = q ∧ a * bM K r = 0 := by
  obtain ⟨z,rfl⟩ := qO a
  obtain ⟨r,y,hr,hI⟩ := simultaneous_trim z.coeff.support q hn (cancelled_terms K z q h)
  refine ⟨r,y,hr,?_⟩
  change mkA K z * bM K r = 0
  have e : z = ∑ p ∈ z.coeff.support, X K p := by
    refine (sum_coeff_single z).symm.trans ?_
    apply Finset.sum_congr rfl
    intro p hp
    rcases Binary.cases' (z.coeff p) with he|he
    · exact (Finsupp.mem_support_iff.1 hp he).elim
    · rw [he]
      rfl
  rw [e,map_sum,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro p hp
  change bM K p * bM K r = 0
  rw [← base_add]
  exact base_bad K (hI p hp)
end

section

/-! ## Tensor products with ideals, grouped by degree -/

variable (L : Ideal (A K))

abbrev Tens := L ⊗[A K] B K

def mult : Tens K L →ₗ[A K] B K :=
  TensorProduct.lift (LinearMap.lsmul (A K) (B K) ∘ₗ L.subtype)

def atom (a : L) (q : Q) : Tens K L := a ⊗ₜ[A K] topMon K q

lemma mult_atom (a : L) (q : Q) : mult K L (atom K L a q) = a.val • topMon K q :=
  rfl

def pack (l : List (L × Q)) : Tens K L :=
  (l.map (λ z ↦ atom K L z.1 z.2)).sum

lemma pack_nil : pack K L [] = 0 := rfl

lemma pack_cons (a : L) (q : Q) (l : List (L × Q)) :
    pack K L ((a,q) :: l) = atom K L a q + pack K L l :=
  by simp [pack]

lemma atom_shift (a : L) (r : P) (y : Q) :
    atom K L a (inc r + y) = atom K L (bM K r • a) y := by
  rw [atom,atom,← mon_smul]
  exact (TensorProduct.smul_tmul (R:=A K) (bM K r) a (topMon K y)).symm

lemma combine {q r : Q} (h : Same q r) (a b : L) :
    ∃ c : L, ∃ y, Same q y ∧ atom K L a q + atom K L b r = atom K L c y := by
  obtain ⟨y,u,v,hu,hv⟩ := lower_pair h
  refine ⟨bM K u • a + bM K v • b,y,hu ▸ same_shift y u,?_⟩
  rw [← hu,← hv,atom_shift,atom_shift,atom,atom,atom,TensorProduct.add_tmul]

lemma collect_atoms (a : L) (q : Q) (l : List (L × Q)) :
    ∃ (b : L) (r : Q) (w : List (L × Q)), Same q r ∧
      (∀ z ∈ w, ¬ Same q z.2) ∧ w.length ≤ l.length ∧
      atom K L a q + pack K L l = atom K L b r + pack K L w := by
  induction l generalizing a q with
  | nil => exact ⟨a,q,[],same_self q,by simp,lr,rfl⟩
  | cons z l ih =>
    obtain ⟨c,s⟩ := z
    by_cases h : Same q s
    · obtain ⟨d,y,hy,he⟩ := combine K L h a c
      obtain ⟨b,r,w,hr,hw,hlen,ha⟩ := ih d y
      refine ⟨b,r,w,hy.trans hr,λ z hz hz' ↦ hw z hz (hy.symm.trans hz'),
        hlen.trans (Nat.le_succ _),?_⟩
      rw [pack_cons,← aa,he,ha]
    · obtain ⟨b,r,w,hr,hw,hlen,ha⟩ := ih a q
      refine ⟨b,r,(c,s)::w,hr,?_,Nat.succ_le_succ hlen,?_⟩
      · intro z hz
        rcases List.mem_cons.1 hz with rfl|h'
        · exact h
        · exact hw z h'
      · rw [pack_cons,pack_cons,add_left_comm,ha,add_left_comm]

lemma kernel_atom [Binary K] (a : L) (q : Q)
    (h : mult K L (atom K L a q) = 0) : atom K L a q = 0 := by
  by_cases hn : J q
  · rw [atom,top_bad K hn,tz]
  rw [mult_atom] at h
  obtain ⟨p,y,he,hp⟩ := clear_kernel K a.val q hn h
  have hz : bM K p • a = 0 := by
    apply sE
    change bM K p * a.val = 0
    rw [mc,hp]
  rw [← he,atom_shift,hz,atom,zt]

lemma pack_add {x y : Tens K L} (hx : ∃ l, x = pack K L l)
    (hy : ∃ l, y = pack K L l) : ∃ l, x+y = pack K L l := by
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := hy
  exact ⟨s++t,by simp [pack]⟩

variable [Binary K]

lemma represent (z : Tens K L) : ∃ l, z = pack K L l := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨[],rfl⟩
  | add x y hx hy => exact pack_add K L hx hy
  | tmul a b =>
    refine B_ind K (C:=λ t ↦ ∃ l, a ⊗ₜ[A K] t = pack K L l) b ?_ ?_ ?_
    · exact ⟨[],by rw [tz,pack_nil]⟩
    · intro x y hx hy
      rw [TensorProduct.tmul_add]
      exact pack_add K L hx hy
    · exact λ q ↦ ⟨[(a,q)],by rw [pack_cons,pack_nil,a0]; rfl⟩

lemma apart (q : Q) (w : List (L × Q)) (hw : ∀ z ∈ w, ¬Same q z.2)
    (t : Q) (ht : ¬J t) (h : Same t q) :
    evalAt K J_up t ht (mult K L (pack K L w)) = 0 := by
  induction w with
  | nil => rw [pack_nil,m0,m0]
  | cons z l ih =>
    obtain ⟨a,s⟩ := z
    have h' : ¬Same t s := λ he ↦ hw _ (List.mem_cons_self) (h.symm.trans he)
    have hl : ∀ z ∈ l, ¬Same q z.2 := λ z hz ↦ hw z (List.mem_cons_of_mem _ hz)
    rw [pack_cons,mA,mA,mult_atom,eval_else K _ _ _ ht h',ih hl,a0]

lemma separate_degree {q r : Q} {b : L} {w : List (L × Q)}
    (hr : Same q r) (hw : ∀ z ∈ w, ¬Same q z.2) {target : B K}
    (h : mult K L (atom K L b r + pack K L w) = target)
    (htarget : ∀ t (ht : ¬J t), ¬Same t q → evalAt K J_up t ht target = 0) :
    mult K L (pack K L w) = 0 := by
  refine detect K J_up _ (λ t ht ↦ ?_)
  by_cases hs : Same t q
  · exact apart K L q w hw t ht hs
  · have hn : ¬Same t r := λ e ↦ hs (e.trans hr.symm)
    have he := htarget t ht hs
    rw [← h,mA,mA,mult_atom,eval_else K _ _ _ ht hn,zA] at he
    exact he

lemma pack_kernel (n : ℕ) (l : List (L × Q)) (hlen : l.length ≤ n)
    (h : mult K L (pack K L l) = 0) : pack K L l = 0 := by
  induction n generalizing l with
  | zero =>
    have e : l = [] := List.length_eq_zero_iff.1 (Nat.eq_zero_of_le_zero hlen)
    rw [e,pack_nil]
  | succ n ih =>
    cases l with
    | nil => exact pack_nil _ _
    | cons z l =>
      obtain ⟨a,q⟩ := z
      obtain ⟨b,r,w,hr,hw,hwl,e⟩ := collect_atoms K L a q l
      rw [pack_cons,e] at h ⊢
      have hw0 := separate_degree K L hr hw h (λ t ht _ ↦ m0 _)
      have hw' := ih w (hwl.trans (Nat.le_of_succ_le_succ hlen)) hw0
      rw [hw',a0] at h ⊢
      exact kernel_atom K L b r h

lemma mult_inj : inj (mult K L) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z h
  obtain ⟨l,rfl⟩ := represent K L z
  exact pack_kernel K L l.length l lr h

lemma flat_AB : Module.Flat (A K) (B K) := by
  apply Module.Flat.iff_lift_lsmul_comp_subtype_injective.mpr
  exact λ M _ ↦ mult_inj K M

lemma unit_preimage (z : Tens K L) (h : mult K L z = 1) : (1:A K) ∈ L := by
  obtain ⟨l,rfl⟩ := represent K L z
  obtain ⟨b,r,w,hr,hw,_,he⟩ := collect_atoms K L 0 0 l
  have h0 : atom K L 0 0 = 0 := by rw [atom,zt]
  rw [h0,zA] at he
  rw [he] at h
  have hw0 := separate_degree K L hr hw h (by
    intro t ht hn
    have he := eval_else K 1 0 t ht hn
    rw [top_zero,smD,m1,one_mul] at he
    exact he)
  rw [mA,hw0,a0,mult_atom] at h
  obtain ⟨p,rfl⟩ := same_zero hr.symm
  rw [smD,← into_base,← map_mul] at h
  have hb : b.val * bM K p = 1 := inject_into K (h.trans (m1 _).symm)
  rw [← hb,mc]
  exact L.mul_mem_left _ b.property

lemma faithful_AB : Module.FaithfullyFlat (A K) (B K) := by
  apply (Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).mpr
  refine ⟨flat_AB K,λ U hU he ↦ ?_⟩
  have hr : U • (⊤ : Submodule (A K) (B K)) ≤ LinearMap.range (mult K U) := by
    apply Submodule.smul_le.mpr
    exact λ r hr n _ ↦ ⟨(⟨r,hr⟩ : U) ⊗ₜ[A K] n,rfl⟩
  rw [he] at hr
  obtain ⟨z,hz⟩ := hr (show (1:B K) ∈ (⊤ : Submodule (A K) (B K)) from Submodule.mem_top)
  exact hU ((Ideal.eq_top_iff_one U).2 (unit_preimage K U z hz))
end

section

/-! ## Affine lifting squares -/
variable [Binary K]

lemma affine_test {C D : Type u} [CR C] [CR D] (u : C →+* D) :
    fs (spm (asH u)) ↔
    ∀ {R S : Type u} [CR R] [CR S] (π : R →+* S),
      onto π → (kr π)^2 = ⊥ →
      ∀ (f : D →+* S) (g : C →+* R), f.comp u = π.comp g →
        ∃ l : D →+* R, π.comp l = f ∧ l.comp u = g := by
  constructor
  · intro h R S _ _ π hπ hk f g he
    have hs : CommSq (spm (asH f)) (spm (asH π))
        (spm (asH u)) (spm (asH g)) := by
      constructor
      rw [← spC,← spC,← ofC,← ofC,he]
    have hL : HasLiftingProperty (spm (asH π))
        (spm (asH u)) :=
      h _ _ (asH π) hπ hk
    obtain ⟨⟨diag,h₁,h₂⟩⟩ := (hL.sq_hasLift hs).exists_lift
    obtain ⟨r,rfl⟩ := spS diag
    rw [← spC] at h₁ h₂
    refine ⟨r.hom,?_,?_⟩
    · exact cg CommRingCat.Hom.hom (spI h₁)
    · exact cg CommRingCat.Hom.hom (spI h₂)
  · intro h R S π hπ hk
    change HasLiftingProperty (spm π) _
    constructor
    intro f g sq
    obtain ⟨f,rfl⟩ := spS f
    obtain ⟨g,rfl⟩ := spS g
    have he := sq.w
    rw [← spC,← spC] at he
    have he' : f.hom.comp u = π.hom.comp g.hom :=
      cg CommRingCat.Hom.hom (spI he)
    obtain ⟨l,hl₁,hl₂⟩ := h π.hom hπ hk f.hom g.hom he'
    refine ⟨⟨⟨spm (asH l),?_,?_⟩⟩⟩
    · rw [← spC]
      exact cg spm (CommRingCat.hom_ext hl₁)
    · rw [← spC]
      exact cg spm (CommRingCat.hom_ext hl₂)

lemma source_smooth :
    fs (spm (asH (constB K))) := by
  rw [affine_test]
  intro R S _ _ π hπ hk f g _
  obtain ⟨l,hl⟩ := lift_B K π hπ hk (from_two K g) f
  exact ⟨l,hl,unique_from_K K _ _⟩

lemma cover_smooth :
    fs (spm (asH (into K))) := by
  rw [affine_test]
  intro R S _ _ π hπ hk f g he
  have h2 := from_two K (g.comp (constA K))
  obtain ⟨l,hl⟩ := lift_B K π hπ hk h2 f
  refine ⟨l,hl,uniq_A K hk h2 _ _ ?_⟩
  rw [← RingHom.comp_assoc,hl,he]

lemma target_failure :
    ¬ fs (spm (asH (constA K))) := by
  rw [affine_test]
  intro h
  obtain ⟨l,hl,_⟩ := h (project K) (project_surj K) (project_ker K)
    (RingHom.id _) (constT K) (unique_from_K K _ _)
  exact no_section K l hl
end
end
end
end

end SmoothDescent
end

open SmoothDescent AlgebraicGeometry

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134596.main) := λ h ↦ by
  let k := ULift (ZMod 2)
  have : Binary k := by
    constructor
    rintro ⟨x⟩
    have he : x = 0 ∨ x = 1 := by fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases he with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  have ff : (asH (into k)).hom.FaithfullyFlat := by
    change (am (A k) (B k)).FaithfullyFlat
    exact RingHom.faithfullyFlat_algebraMap_iff.2 (faithful_AB k)
  obtain ⟨flat,surj⟩ := (flat_and_surjective_SpecMap_iff (asH (into k))).2 ff
  apply target_failure k
  refine h k _ _ (spm (asH (constB k)))
    (spm (asH (constA k))) (spm (asH (into k)))
    ?_ ⟨flat,surj,by infer_instance⟩ (cover_smooth k) (source_smooth k)
  rw [← spC,← ofC]
  rfl
