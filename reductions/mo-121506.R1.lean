import OMAStatements.S_mo_121506
import Mathlib

/-!
Credit: @mjkang-estrella

Monsky's criterion via a normal affine model in characteristic two.
The geometric inputs are separated from the algebra of the descent.
See the written argument on the problem board, notes 3416125, 3416126,
3416140. The argument below never divides by the order of L.
-/

namespace OMA.R_mo_121506_R1

open OMA.S_mo_121506 CategoryTheory

/-- The classical side of Monsky's normalization conjecture. Here δ
is the series of positive odd squares and D is the ring on δ(q), δ(q^p).
The intersection enforces membership in the fraction field of D. -/
def H1 : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 →
    let R := PowerSeries (ZMod 2)
    let e : R →+* R := (PowerSeries.expand p hp.ne_zero).toRingHom
    let δ : R := PowerSeries.mk fun n =>
      if Odd (Nat.sqrt n) ∧ (Nat.sqrt n) ^ 2 = n then 1 else 0
    let D := Subring.closure ({δ, e δ} : Set R)
    let j := algebraMap R (FractionRing R)
    let A := (integralClosure D R).toSubring ⊓ (Subfield.closure (j '' (D : Set R))).toSubring.comap j
    ∀ f : R, IsModularOfLevel p f ↔ f ∈ A

/-- Regularity of invariant theta polynomials on the normal affine
model and finiteness of the coordinate map. -/
def H2 : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 →
    let R := PowerSeries (ZMod 2)
    let e : R →+* R := (PowerSeries.expand p hp.ne_zero).toRingHom
    let δ : R := PowerSeries.mk fun n =>
      if Odd (Nat.sqrt n) ∧ (Nat.sqrt n) ^ 2 = n then 1 else 0
    let D := Subring.closure ({δ, e δ} : Set R)
    let j := algebraMap R (FractionRing R)
    let A := (integralClosure D R).toSubring ⊓ (Subfield.closure (j '' (D : Set R))).toSubring.comap j
    let B := Subring.closure (Bprime p)
    let C := A.map e
    ∃ h : B ≤ C, (Subring.inclusion h).Finite

/-- The theta invariants distinguish geometric points, equivalently
they distinguish morphisms to every field. -/
def H3 : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 →
    let R := PowerSeries (ZMod 2)
    let e : R →+* R := (PowerSeries.expand p hp.ne_zero).toRingHom
    let δ : R := PowerSeries.mk fun n =>
      if Odd (Nat.sqrt n) ∧ (Nat.sqrt n) ^ 2 = n then 1 else 0
    let D := Subring.closure ({δ, e δ} : Set R)
    let j := algebraMap R (FractionRing R)
    let A := (integralClosure D R).toSubring ⊓ (Subfield.closure (j '' (D : Set R))).toSubring.comap j
    let B := Subring.closure (Bprime p)
    let C := A.map e
    ∀ (h : B ≤ C) (K : Type) [Field K] (f g : C →+* K),
      f.comp (Subring.inclusion h) = g.comp (Subring.inclusion h) → f = g

/-- Relative Frobenius generates the ring. On a smooth affine curve
this follows from separation of first jets at each geometric point. -/
def H4 : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 →
    let R := PowerSeries (ZMod 2)
    let e : R →+* R := (PowerSeries.expand p hp.ne_zero).toRingHom
    let δ : R := PowerSeries.mk fun n =>
      if Odd (Nat.sqrt n) ∧ (Nat.sqrt n) ^ 2 = n then 1 else 0
    let D := Subring.closure ({δ, e δ} : Set R)
    let j := algebraMap R (FractionRing R)
    let A := (integralClosure D R).toSubring ⊓ (Subfield.closure (j '' (D : Set R))).toSubring.comap j
    let B := Subring.closure (Bprime p)
    let C := A.map e
    ∀ (h : B ≤ C) (c : C),
      c ∈ Subring.closure (Set.range (Subring.inclusion h) ∪ Set.range (fun y : C => y ^ 2))

/-- A finite map in characteristic two is onto as a ring map if it
separates field-valued points and generates the target over its squares.
In a pair of parallel arrows the ideal of differences is finitely
generated, lies in the nilradical, and equals its square. -/
lemma finite_descent {B C : Type} [CommRing B] [CommRing C] [CharP C 2]
    (i : B →+* C) (hf : i.Finite)
    (hpts : ∀ (K : Type) [Field K] (f g : C →+* K), f.comp i = g.comp i → f = g)
    (hsq : ∀ c : C, c ∈ Subring.closure (Set.range i ∪ Set.range (fun y : C => y ^ 2))) :
    Function.Surjective i := by
  let := i.toAlgebra
  have hfin : Module.Finite B C := hf
  obtain ⟨s, hfs, hspan⟩ := Submodule.fg_def.mp hfin.fg_top
  suffices he : ∀ (S : Type) [CommRing S] (f g : C →+* S), f.comp i = g.comp i → f = g by
    have : Epi (CommRingCat.ofHom i) := by
      constructor
      intro S f g h
      apply CommRingCat.hom_ext
      exact he S f.hom g.hom (congrArg CommRingCat.Hom.hom h)
    exact RingHom.surjective_of_epi_of_finite (CommRingCat.ofHom i) hf
  intro S _ f g h
  let d := fun c : C => f c - g c
  let I := Ideal.span (d '' s)
  have hfg : I.FG := Submodule.fg_span (hfs.image d)
  have hd (x : C) : f x - g x ∈ I := by
    have hx : x ∈ Submodule.span B s := hspan.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact Ideal.subset_span ⟨y, hy, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact I.add_mem hx hy
    | smul a y _ hy =>
      change f (i a * y) - g (i a * y) ∈ I
      have ha : f (i a) = g (i a) := DFunLike.congr_fun h a
      rw [map_mul, map_mul, ha, ← mul_sub]
      exact I.mul_mem_left _ hy
  have hn : I ≤ nilradical S := by
    rw [nilradical_eq_sInf]
    refine le_sInf fun P hp => ?_
    have : P.IsPrime := hp
    let q := Ideal.Quotient.mk P
    let j := algebraMap (S ⧸ P) (FractionRing (S ⧸ P))
    have he := hpts (FractionRing (S ⧸ P)) ((j.comp q).comp f) ((j.comp q).comp g)
      (congrArg (fun r => (j.comp q).comp r) h)
    apply Ideal.span_le.mpr
    rintro _ ⟨x, _, rfl⟩
    exact Ideal.Quotient.eq.mp (IsFractionRing.injective (S ⧸ P) (FractionRing (S ⧸ P))
      (DFunLike.congr_fun he x))
  have hs : I ≤ I • I := by
    rw [Ideal.smul_eq_mul]
    let q := Ideal.Quotient.mk (I * I)
    have he : Subring.closure (Set.range i ∪ Set.range (fun y : C => y ^ 2)) ≤
        (q.comp f).eqLocus (q.comp g) := by
      apply Subring.closure_le.mpr
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · exact congrArg q (show f (i a) = g (i a) from DFunLike.congr_fun h a)
      · apply RingHom.mem_eqLocus.mpr
        apply Ideal.Quotient.eq.mpr
        have hneg : -(g c) = g c := by rw [← map_neg, CharTwo.neg_eq]
        change f (c ^ 2) - g (c ^ 2) ∈ I * I
        have heq : f c + g c = f c - g c := by rw [sub_eq_add_neg, hneg]
        rw [map_pow, map_pow, sq_sub_sq, heq]
        exact Ideal.mul_mem_mul (hd c) (hd c)
    apply Ideal.span_le.mpr
    rintro _ ⟨x, _, rfl⟩
    exact Ideal.Quotient.eq.mp (RingHom.mem_eqLocus.mp (he (hsq x)))
  have hbot : I = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I I hfg hs
    (by rw [Ideal.jacobson_bot]; exact hn.trans (nilradical_le_jacobson S))
  exact RingHom.ext fun x => sub_eq_zero.mp (Ideal.mem_bot.mp (hbot ▸ hd x))

/-- The image in the problem is already closed under ring operations.
This uses invariance in the polynomial ring before applying aeval. -/
lemma theta_closed (p : ℕ) :
    (Subring.closure (Bprime p) : Set (PowerSeries (ZMod 2))) = Bprime p := by
  let T : Subring (MvPolynomial (L p) (ZMod 2)) := {
    carrier := Pprime p
    zero_mem' := ⟨MvPolynomial.isWeightedHomogeneous_zero _ _ _, fun m => map_zero _⟩
    one_mem' := ⟨MvPolynomial.isWeightedHomogeneous_one _ _, fun m => map_one _⟩
    add_mem' := by
      rintro Q P ⟨hQ, rQ⟩ ⟨hP, rP⟩
      exact ⟨hQ.add hP, fun m => by rw [map_add, rQ m, rP m]⟩
    neg_mem' := by
      rintro Q ⟨hQ, rQ⟩
      exact ⟨hQ.neg, fun m => by rw [map_neg, rQ m]⟩
    mul_mem' := by
      rintro Q P ⟨hQ, rQ⟩ ⟨hP, rP⟩
      exact ⟨by simpa only [zero_add] using hQ.mul hP, fun m => by rw [map_mul, rQ m, rP m]⟩
  }
  let U := T.map (MvPolynomial.aeval (thetaL p)).toRingHom
  change (Subring.closure (U : Set (PowerSeries (ZMod 2))) : Set _) = (U : Set (PowerSeries (ZMod 2)))
  rw [Subring.closure_eq]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_121506.main := by
  intro hA hF hP hS p hp h2 f
  let R := PowerSeries (ZMod 2)
  let e : R →+* R := (PowerSeries.expand p hp.ne_zero).toRingHom
  let δ : R := PowerSeries.mk fun n =>
    if Odd (Nat.sqrt n) ∧ (Nat.sqrt n) ^ 2 = n then 1 else 0
  let D := Subring.closure ({δ, e δ} : Set R)
  let j := algebraMap R (FractionRing R)
  let A := (integralClosure D R).toSubring ⊓ (Subfield.closure (j '' (D : Set R))).toSubring.comap j
  let B := Subring.closure (Bprime p)
  let C := A.map e
  obtain ⟨h, hf⟩ : ∃ h : B ≤ C, (Subring.inclusion h).Finite := hF p hp h2
  have : CharP R 2 := charP_of_injective_ringHom (PowerSeries.C_injective (R := ZMod 2)) 2
  have hsurj := finite_descent (Subring.inclusion h) hf (hP p hp h2 h) (hS p hp h2 h)
  have heq : B = C := le_antisymm h (by
    intro z hz
    obtain ⟨b, hb⟩ := hsurj ⟨z, hz⟩
    have hv : (b : R) = z := congrArg Subtype.val hb
    exact hv ▸ b.property)
  have hei : Function.Injective e := by
    intro f g hfg
    ext n
    have hh := congrArg (PowerSeries.coeff (p * n)) hfg
    change (PowerSeries.expand p hp.ne_zero f).coeff (p * n) =
      (PowerSeries.expand p hp.ne_zero g).coeff (p * n) at hh
    simpa only [PowerSeries.coeff_expand_mul] using hh
  have hw : IsModularOfLevel p f ↔ f ∈ A := hA p hp h2 f
  rw [hw, ← theta_closed p]
  change f ∈ A ↔ e f ∈ B
  rw [heq]
  exact ⟨fun hf => ⟨f, hf, rfl⟩, fun ⟨g, hg, hgf⟩ => hei hgf ▸ hg⟩

end OMA.R_mo_121506_R1
