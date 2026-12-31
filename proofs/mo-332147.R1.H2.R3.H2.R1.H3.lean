import OMAReductions.R_mo_332147_R1_H2_R3_H2_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
/-!
Use Q(sqrt(2n),sqrt(-2)) in the independent case. The product of
the two generators divided by two has square -n. Thus the integral
trace matrix of 1, sqrt(-n), sqrt(2n), sqrt(-2) has determinant
1024 n^2 even when n has large square factors. The case where 2n
is a square only needs Q(sqrt(-n)).
-/
open NumberField
open scoped NumberField
namespace SunFields

variable {K : Type} [Field K] [NumberField K]

theorem discr_divides {m : ℕ} (d : Module.finrank ℚ K = m) (v : Fin m → 𝓞 K) :
    NumberField.discr K ∣ Algebra.discr ℤ v := by
  let b := RingOfIntegers.basis K
  let e := Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis b).symm.trans
    ((RingOfIntegers.rank K).trans d))
  let c := b.reindex e
  have h := Algebra.discr_of_matrix_vecMul c (c.toMatrix v)
  rw [Module.Basis.toMatrix_map_vecMul,NumberField.discr_eq_discr] at h
  rw [h]
  exact dvd_mul_left _ _

theorem introot {L : Type} [Field L] (t : ℤ) (x : L) (eq : x^2 = (t : L)) :
    ∃ u : 𝓞 L, (u : L) = x ∧ u^2 = (t : 𝓞 L) := by
  have ix : IsIntegral ℤ x := by
    refine IsIntegral.of_pow (n := 2) (by decide) ?_
    rw [eq,← map_intCast (algebraMap ℤ L)]
    exact isIntegral_algebraMap
  let y : 𝓞 L := ⟨x,ix⟩
  refine ⟨y,rfl,?_⟩
  apply RingOfIntegers.coe_injective
  rw [map_pow,map_intCast]
  exact eq

theorem trace_flip (u : 𝓞 K) (σ : K ≃ₐ[ℚ] K) (e : σ (u : K) = -(u : K)) :
    Algebra.trace ℤ (𝓞 K) u = 0 := by
  let s := (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toIntAlgEquiv
  have eq : s u = -u := by
    apply RingOfIntegers.coe_injective
    rw [map_neg]
    exact e
  have h := Algebra.trace_eq_of_algEquiv s u
  rw [eq,map_neg] at h
  omega

theorem trace_prod (u v : 𝓞 K) (σ : K ≃ₐ[ℚ] K)
    (e : σ (u : K) = -(u : K)) (f : σ (v : K) = (v : K)) :
    Algebra.trace ℤ (𝓞 K) (u*v) = 0 := by
  apply trace_flip _ σ
  change σ (algebraMap (𝓞 K) K (u*v)) = -algebraMap (𝓞 K) K (u*v)
  rw [map_mul,map_mul]
  change σ (u : K) * σ (v : K) = -((u : K)*(v : K))
  rw [e,f,neg_mul]

theorem trace_z {m : ℕ} (d : Module.finrank ℚ K = m) (t : ℤ) :
    Algebra.trace ℤ (𝓞 K) (t : 𝓞 K) = m*t := by
  have h := Algebra.trace_algebraMap (S := 𝓞 K) t
  rw [RingOfIntegers.rank,d,nsmul_eq_mul, eq_intCast] at h
  exact h

theorem disc_two {n : ℕ} (hn : 0 < n) (rank : Module.finrank ℚ K = 2)
    (u : 𝓞 K) (hu : u^2 = -(n : 𝓞 K)) (a : Algebra.trace ℤ (𝓞 K) u = 0) :
    (NumberField.discr K).natAbs ≤ 1024*n^2 := by
  let v : Fin 2 → 𝓞 K := ![1,u]
  have hu' : Algebra.trace ℤ (𝓞 K) (u*u) = -2*(n:ℤ) := by
    rw [←sq,hu]
    have h := trace_z rank (-(n : ℤ))
    push_cast at h
    linarith
  have h1 : Algebra.trace ℤ (𝓞 K) 1 = 2 := by simpa using trace_z rank 1
  have eq : Algebra.discr ℤ v = -4*(n:ℤ) := by
    rw [Algebra.discr_def,Matrix.det_fin_two]
    simp [Algebra.traceMatrix_apply,Algebra.traceForm_apply,v,hu',h1,a]
    ring
  have dv := discr_divides rank v
  rw [eq] at dv
  have h : (NumberField.discr K).natAbs ∣ 4*n := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr dv
  exact (Nat.le_of_dvd (by positivity) h).trans (by nlinarith)

set_option maxHeartbeats 800000 in
theorem disc_four {n : ℕ} (hn : 0 < n) (rank : Module.finrank ℚ K = 4)
    (u v w : 𝓞 K) (hu : u^2 = -(n : 𝓞 K)) (hv : v^2 = 2*(n : 𝓞 K)) (hw : w^2 = -2)
    (a : Algebra.trace ℤ (𝓞 K) u = 0) (b : Algebra.trace ℤ (𝓞 K) v = 0)
    (c : Algebra.trace ℤ (𝓞 K) w = 0) (ab : Algebra.trace ℤ (𝓞 K) (u*v) = 0)
    (ac : Algebra.trace ℤ (𝓞 K) (u*w) = 0) (bc : Algebra.trace ℤ (𝓞 K) (v*w) = 0) :
    (NumberField.discr K).natAbs ≤ 1024*n^2 := by
  let x : Fin 4 → 𝓞 K := ![1,u,v,w]
  let y : Fin 4 → ℤ := ![4, -4*(n:ℤ), 8*n, -8]
  have h1 : Algebra.trace ℤ (𝓞 K) 1 = 4 := by simpa using trace_z rank 1
  have h2 : Algebra.trace ℤ (𝓞 K) (u*u) = -4*(n:ℤ) := by
    rw [←sq,hu]
    have h := trace_z rank (-(n : ℤ))
    push_cast at h
    linarith
  have h3 : Algebra.trace ℤ (𝓞 K) (v*v) = 8*(n:ℤ) := by
    rw [←sq,hv]
    have h := trace_z rank (2*(n : ℤ))
    push_cast at h
    linarith
  have h4 : Algebra.trace ℤ (𝓞 K) (w*w) = -8 := by
    rw [←sq,hw]
    have h := trace_z rank (-2)
    norm_num at h ⊢
    exact h
  have mat : Algebra.traceMatrix ℤ x = Matrix.diagonal y := by
    ext i j
    rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply]
    fin_cases i <;> fin_cases j <;>
      simp [x,y,h1,h2,h3,h4,a,b,c,ab,ac,bc,
        show v*u = u*v from mul_comm _ _,show w*u = u*w from mul_comm _ _,
        show w*v = v*w from mul_comm _ _]
  have eq : Algebra.discr ℤ x = 1024*(n:ℤ)^2 := by
    rw [Algebra.discr_def,mat,Matrix.det_diagonal,Fin.prod_univ_four]
    simp [y]
    ring
  have dv := discr_divides rank x
  rw [eq] at dv
  apply Nat.le_of_dvd (by positivity)
  simpa [Int.natAbs_mul,Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr dv

end SunFields

namespace SunFields

open QuadraticAlgebra

def twist {A : Type} [CommRing A] (D : A) (τ : A ≃+* A) (ht : ∀ x, τ (τ x) = x)
    (hd : τ D = D) (c : ℤ) (hc : c = -1 ∨ c = 1) :
    QuadraticAlgebra A D 0 ≃+* QuadraticAlgebra A D 0 where
  toFun z := ⟨τ z.re, c * τ z.im⟩
  invFun z := ⟨τ z.re, c * τ z.im⟩
  left_inv z := by rcases hc with rfl|rfl <;> ext <;> simp [ht]
  right_inv z := by rcases hc with rfl|rfl <;> ext <;> simp [ht]
  map_add' z w := by ext <;> simp; ring
  map_mul' z w := by rcases hc with rfl|rfl <;> ext <;> simp [hd]; ring

def signChange (D : ℚ) (c : ℤ) (hc : c = -1 ∨ c = 1) :
    QuadraticAlgebra ℚ D 0 ≃+* QuadraticAlgebra ℚ D 0 :=
  twist D (RingEquiv.refl _) (fun _ => rfl) rfl c hc

theorem signChange_sq (D : ℚ) (c : ℤ) (hc : c = -1 ∨ c = 1)
    (x : QuadraticAlgebra ℚ D 0) : signChange D c hc (signChange D c hc x) = x := by
  change (⟨x.re,(c:ℚ)*((c:ℚ)*x.im)⟩ : QuadraticAlgebra ℚ D 0) = x
  rcases hc with rfl|rfl <;> simp

abbrev Base (n : ℕ) := QuadraticAlgebra ℚ (2*n) 0
abbrev Wide (n : ℕ) := QuadraticAlgebra (Base n) (-2) 0
abbrev Small (n : ℕ) := QuadraticAlgebra ℚ (-(n:ℚ)) 0

def sx (n : ℕ) : Small n := ⟨0,1⟩
def x (n : ℕ) : Wide n := ⟨0,⟨0,1/2⟩⟩
def y (n : ℕ) : Wide n := ⟨⟨0,1⟩,0⟩
def z (n : ℕ) : Wide n := ⟨0,1⟩

theorem sx_sq (n : ℕ) : sx n ^ 2 = -(n : Small n) := by
  ext <;> simp [sx,sq]
theorem x_sq (n : ℕ) : x n ^ 2 = -(n : Wide n) := by
  ext <;> norm_num [x,sq]; ring
theorem y_sq (n : ℕ) : y n ^ 2 = 2*(n : Wide n) := by
  ext <;> norm_num [y,sq]
theorem z_sq (n : ℕ) : z n ^ 2 = -2 := by
  ext <;> norm_num [z,sq]

theorem small_field (n : ℕ) (hn : 0 < n) : Fact (∀ r : ℚ, r^2 ≠ -(n : ℚ) + 0*r) := by
  constructor
  intro r
  have : (0 : ℚ) < n := by exact_mod_cast hn
  nlinarith [sq_nonneg r]

theorem base_field (n : ℕ) (hs : ¬IsSquare (2*n)) :
    Fact (∀ r : ℚ, r^2 ≠ 2*n + 0*r) := by
  constructor
  intro r h
  apply hs
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨r,?_⟩
  push_cast
  simpa [sq] using h.symm

theorem wide_field (n : ℕ) : Fact (∀ r : Base n, r^2 ≠ -2 + 0*r) := by
  constructor
  intro r h
  have h1 := congrArg QuadraticAlgebra.re h
  norm_num [sq] at h1
  nlinarith [sq_nonneg r.re, mul_nonneg (Nat.cast_nonneg (α := ℚ) n) (sq_nonneg r.im)]

theorem act_sx (n : ℕ) (a : ℤ) (ha : a = -1 ∨ a = 1) :
    signChange (-(n:ℚ)) a ha (sx n) = (a:Small n) * sx n := by
  change (⟨0,(a:ℚ)*1⟩ : Small n) = _
  ext <;> simp [sx]

def action (n : ℕ) (a b : ℤ) (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) :
    Wide n ≃+* Wide n :=
  twist (-2) (signChange (2*n) b hb) (signChange_sq _ _ _) (by rw [map_neg,map_ofNat])
    (a*b) (by rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num)

theorem act_x (n : ℕ) (a b : ℤ) (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) :
    action n a b ha hb (x n) = (a : Wide n) * x n := by
  change (⟨⟨0,(b:ℚ)*0⟩,((↑(a*b) : Base n) * ⟨0,(b:ℚ)*(1/2)⟩)⟩ : Wide n) = _
  rcases hb with rfl|rfl <;> ext <;> simp [x]

theorem act_y (n : ℕ) (a b : ℤ) (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) :
    action n a b ha hb (y n) = (b : Wide n) * y n := by
  change (⟨⟨0,(b:ℚ)*1⟩,((↑(a*b) : Base n) * ⟨0,(b:ℚ)*0⟩)⟩ : Wide n) = _
  ext <;> simp [y]

theorem act_z (n : ℕ) (a b : ℤ) (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) :
    action n a b ha hb (z n) = (↑(a*b) : Wide n) * z n := by
  change (⟨⟨0,(b:ℚ)*0⟩,((↑(a*b) : Base n) * ⟨1,(b:ℚ)*0⟩)⟩ : Wide n) = _
  ext <;> simp [z]

end SunFields


open NumberField
open scoped NumberField

namespace SunFields

def pm : Bool → ℤ := fun b => if b then 1 else -1

theorem pm_spec (b : Bool) : pm b = -1 ∨ pm b = 1 := by cases b <;> simp [pm]
theorem pm_inj : Function.Injective pm := by
  intro b c h
  cases b <;> cases c <;> simp_all [pm]

theorem verify_galois {K : Type} [Field K] [NumberField K] {I : Type} [Fintype I]
    (f : I → (K ≃ₐ[ℚ] K)) (hf : Function.Injective f)
    (h : Fintype.card I = Module.finrank ℚ K) : IsGalois ℚ K := by
  classical
  apply IsGalois.of_card_aut_eq_finrank
  rw [Nat.card_eq_fintype_card]
  exact le_antisymm AlgEquiv.card_le (h ▸ Fintype.card_le_of_injective f hf)

set_option maxHeartbeats 800000 in
theorem quartic (n : ℕ) (hn : 0 < n) (hs : ¬IsSquare (2*n))
    (a b : ℤ) (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      Module.finrank ℚ K ≤ 4 ∧ (NumberField.discr K).natAbs ≤ 1024*n^2 ∧
      ∃ (σ : K ≃ₐ[ℚ] K) (u v : 𝓞 K),
        u^2 = -(n : 𝓞 K) ∧ v^2 = 2*(n : 𝓞 K) ∧
        σ (u : K) = (a : K)*(u : K) ∧ σ (v : K) = (b : K)*(v : K) := by
  let _ := base_field n hs
  let _ := wide_field n
  let _ : IsScalarTower ℚ (Base n) (Wide n) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Module.Finite ℚ (Wide n) := Module.Finite.trans (Base n) (Wide n)
  let _ : NumberField (Wide n) := NumberField.mk
  have rank : Module.finrank ℚ (Wide n) = 4 := by
    rw [← Module.finrank_mul_finrank ℚ (Base n) (Wide n)]
    have l1 : Module.finrank ℚ (Base n) = 2 := QuadraticAlgebra.finrank_eq_two _ _
    have l2 : Module.finrank (Base n) (Wide n) = 2 := QuadraticAlgebra.finrank_eq_two _ _
    rw [l1, l2]
  have hx : x n ≠ 0 := by
    intro he
    have h := x_sq n
    rw [he,zero_pow (by decide),eq_neg_iff_add_eq_zero,zero_add] at h
    exact hn.ne' (by exact_mod_cast h)
  have hy : y n ≠ 0 := by
    intro he
    have h := y_sq n
    rw [he,zero_pow (by decide)] at h
    have hn' : (n:Wide n) ≠ 0 := by exact_mod_cast hn.ne'
    exact (mul_ne_zero (by norm_num : (2 : Wide n) ≠ 0) hn') h.symm
  let f := fun (t : Bool × Bool) =>
    (action n (pm t.1) (pm t.2) (pm_spec _) (pm_spec _)).toRatAlgEquiv
  have inj : Function.Injective f := by
    intro i j eq
    have Xe := congrArg (fun g : Wide n ≃ₐ[ℚ] Wide n => g (x n)) eq
    have Ye := congrArg (fun g : Wide n ≃ₐ[ℚ] Wide n => g (y n)) eq
    simp only [f, RingEquiv.toRatAlgEquiv_apply, act_x] at Xe
    simp only [f, RingEquiv.toRatAlgEquiv_apply, act_y] at Ye
    exact Prod.ext (pm_inj (Int.cast_injective (mul_right_cancel₀ hx Xe)))
      (pm_inj (Int.cast_injective (mul_right_cancel₀ hy Ye)))
  let gal := verify_galois f inj (by rw [rank];simp)
  obtain ⟨u,eu,uu⟩ := introot (-(n:ℤ)) (x n) (by push_cast;exact x_sq n)
  obtain ⟨v,ev,vv⟩ := introot (2*n) (y n) (by push_cast;exact y_sq n)
  obtain ⟨w,ew,ww⟩ := introot (-2) (z n) (by push_cast;exact z_sq n)
  push_cast at uu vv ww
  refine ⟨Wide n,inferInstance,inferInstance,gal,rank.le,?_,
    (action n a b ha hb).toRatAlgEquiv,u,v,uu,vv,?_,?_⟩
  · let s := (action n (-1) 1 (.inl rfl) (.inr rfl)).toRatAlgEquiv
    let t := (action n 1 (-1) (.inr rfl) (.inl rfl)).toRatAlgEquiv
    have su : s (u : Wide n) = -(u : Wide n) := by
      rw [eu];simp only [s, RingEquiv.toRatAlgEquiv_apply,act_x];norm_num
    have sv : s (v : Wide n) = (v : Wide n) := by
      rw [ev];simp only [s, RingEquiv.toRatAlgEquiv_apply,act_y];norm_num
    have tu : t (u : Wide n) = (u : Wide n) := by
      rw [eu];simp only [t, RingEquiv.toRatAlgEquiv_apply,act_x];norm_num
    have tv : t (v : Wide n) = -(v : Wide n) := by
      rw [ev];simp only [t, RingEquiv.toRatAlgEquiv_apply,act_y];norm_num
    have sw : s (w : Wide n) = -(w : Wide n) := by
      rw [ew];simp only [s, RingEquiv.toRatAlgEquiv_apply,act_z];norm_num
    have tw : t (w : Wide n) = -(w : Wide n) := by
      rw [ew];simp only [t, RingEquiv.toRatAlgEquiv_apply,act_z];norm_num
    exact disc_four hn rank u v w uu vv ww (trace_flip u s su) (trace_flip v t tv)
      (trace_flip w s sw) (trace_prod u v s su sv) (by rw [mul_comm u w];exact trace_prod w u t tw tu)
      (by rw [mul_comm v w];exact trace_prod w v s sw sv)
  · rw [eu]
    exact act_x n a b ha hb
  · rw [ev]
    exact act_y n a b ha hb

end SunFields

open NumberField SunFields
open scoped NumberField

theorem OMA.solution : OMA.R_mo_332147_R1_H2_R3_H2_R1.H3 := by
  intro n hn a b ha hb ok
  by_cases hs : IsSquare (2*n)
  swap
  · exact quartic n hn hs a b ha hb
  have hb1 := ok.resolve_right (not_not.mpr hs)
  subst b
  obtain ⟨m,hm⟩ := hs
  let _ := small_field n hn
  let _ : NumberField (Small n) := NumberField.mk
  have rank : Module.finrank ℚ (Small n) = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hx : sx n ≠ 0 := by
    intro he
    have h := sx_sq n
    rw [he,zero_pow (by decide),eq_neg_iff_add_eq_zero,zero_add] at h
    exact hn.ne' (by exact_mod_cast h)
  let f := fun t : Bool => (signChange (-(n:ℚ)) (pm t) (pm_spec _)).toRatAlgEquiv
  have inj : Function.Injective f := by
    intro i j eq
    have xe := congrArg (fun g : Small n ≃ₐ[ℚ] Small n => g (sx n)) eq
    simp only [f, RingEquiv.toRatAlgEquiv_apply, act_sx] at xe
    exact pm_inj (Int.cast_injective (mul_right_cancel₀ hx xe))
  let gal := verify_galois f inj (by rw [rank];simp)
  obtain ⟨u,eu,uu⟩ := introot (-(n:ℤ)) (sx n) (by push_cast;exact sx_sq n)
  push_cast at uu
  let s := (signChange (-(n:ℚ)) (-1) (.inl rfl)).toRatAlgEquiv
  have su : s (u : Small n) = -(u : Small n) := by
    rw [eu];simp only [s, RingEquiv.toRatAlgEquiv_apply,act_sx];norm_num
  let σ := (signChange (-(n:ℚ)) a ha).toRatAlgEquiv
  refine ⟨Small n,inferInstance,inferInstance,gal,rank.le.trans (by decide),
    disc_two hn rank u uu (trace_flip u s su),σ,u,(m : 𝓞 (Small n)),uu,?_,?_,?_⟩
  · rw [sq]
    have h := congrArg (Nat.cast : ℕ → 𝓞 (Small n)) hm.symm
    push_cast at h
    exact h
  · rw [eu]; exact act_sx n a ha
  · change σ (algebraMap (𝓞 (Small n)) (Small n) (m:𝓞 (Small n))) =
      ((1 : ℤ) : Small n) * algebraMap (𝓞 (Small n)) (Small n) (m:𝓞 (Small n))
    rw [map_natCast,map_natCast,Int.cast_one,one_mul]

